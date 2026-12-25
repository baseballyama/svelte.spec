#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-21-stdlib-motion-03) for the configurations
 * of the functions of svelte/transition (sec-transition-common) and for the css of `fade`, `blur`,
 * `fly` and `scale`, from the Lean model of SvelteRender/Pkg21StdlibMotion03*.lean: the command
 * `svelte-model transition-config`, which runs `transition`, `crossfadeConfiguration` and `cssText`,
 * the functions that the theorems are about.
 *
 * - defaults-<function>: the call without parameters, with `undefined`, `{}`, every parameter
 *   `undefined`, one parameter given, all of them given, and `null` (lib.transition.params-default,
 *   .config-shape, .<function>.config); the easing function is compared at sample times;
 * - css-<function>: the declarations of `fade`, `blur`, `fly` and `scale` with base transforms and
 *   filters (lib.transition.<function>.css);
 * - unit-fly, unit-blur: Numbers, numerals and units (lib.transition.css-unit);
 * - computed-at-call: the styles change between the call and `css` (lib.transition.computed-at-call).
 *
 * The expected declarations of these four functions are those of the clause (`specDecls`), those of
 * `slide`, `draw` and `crossfade` the parsed text of the model.
 *
 * Before it writes, the script checks the model itself, and fails if
 * - a term of Pkg21StdlibMotion03Source.lean is not the parsed function of
 *   node_modules/svelte/src/transition/index.js (lib/transition-ast.js);
 * - on 700 pseudorandom calls, the model and the real module in Node.js, with stubs of
 *   `getComputedStyle` and of the elements, differ in a property or in one character of a css text;
 * - a css text of `fade`, `blur`, `fly` or `scale` does not have the declarations of the clause.
 *
 *   node tools/lean-packages/21-stdlib-motion-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import * as library from 'svelte/transition';
import { transitionTerms, UNIT_RE } from './lib/transition-ast.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-21-stdlib-motion-03');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const model = (/** @type {any} */ input) => {
	const out = JSON.parse(execFileSync(BIN, ['transition-config'], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(out.error);
	return out;
};

// ---- the terms of the model against the source ------------------------------------------------
{
	const terms = model({ terms: true });
	const source = transitionTerms(fs.readFileSync(path.join(ROOT, 'node_modules/svelte/src/transition/index.js'), 'utf8'));
	if (terms.unitRe !== UNIT_RE) throw new Error(`the regular expression of the model is ${terms.unitRe}`);
	const line = (/** @type {string} */ s) => s.replace(/\n */g, ' ').replace(/\\u0009/g, '\\t');
	for (const [which, print] of /** @type {const} */ ([['functions', line], ['own', JSON.stringify]])) {
		const a = /** @type {Record<string, any>} */ (terms[which]);
		const b = /** @type {Record<string, any>} */ (source[which]);
		for (const n of new Set([...Object.keys(a), ...Object.keys(b)]))
			if (!a[n] || !b[n] || print(a[n]) !== print(b[n])) throw new Error(`the term of ${n} in the model is not that of the file:\n${a[n]}\n${b[n]}`);
	}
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
	if (typeof v === 'boolean') return v;
	if (typeof v === 'number') return { num: encode(v) };
	if (typeof v === 'string') return { str: v };
	return { fn: fns.indexOf(v) };
}
/** A value as JavaScript source. */
function js(/** @type {any} */ v) {
	if (typeof v === 'function') return `fns[${fns.indexOf(v)}]`;
	if (Object.is(v, -0)) return '-0';
	return typeof v === 'string' ? JSON.stringify(v).replace(/\u00a0/g, '\\u00a0') : String(v);
}
const jsObject = (/** @type {Record<string, any>} */ o) => `{ ${Object.entries(o).map(([k, v]) => `${k}: ${js(v)}`).join(', ')} }`.replace('{  }', '{}');

/**
 * A call: the function, the computed styles at the call, the parameters, the styles at the calls
 * of css, and these calls.
 * @typedef {{ fn: string, style: Record<string, string>, params?: Record<string, any> | null, omitted?: boolean, later?: Record<string, string>, calls: Array<[number, number]>,
 *   length?: number, rect?: Record<string, number>, from?: Record<string, number>, defaults?: Record<string, any> }} Call
 */

const SAMPLES = [0, 0.125, 0.4, 0.5, 0.75, 1];
const numbers = (/** @type {Record<string, number> | undefined} */ o) => Object.fromEntries(Object.entries(o ?? {}).map(([k, v]) => [k, encode(v)]));
const properties = (/** @type {Record<string, any>} */ o) => Object.entries(o).map(([k, v]) => [k, encodeValue(v)]);

function inputOf(/** @type {Call} */ c) {
	return {
		fn: c.fn,
		style: c.style,
		later: c.later ?? c.style,
		length: encode(c.length ?? 0),
		rect: numbers(c.rect),
		from: numbers(c.from),
		params: c.params ? { props: properties(c.params) } : encodeValue(c.params),
		defaults: properties(c.defaults ?? {}),
		calls: c.calls.map((x) => x.map(encode)),
		samples: SAMPLES.map(encode)
	};
}

/** The declarations of a css text, normalized as sec-stdlib-motion-conventions allows. */
function decls(/** @type {string} */ css) {
	return css
		.split(';')
		.map((s) => s.trim())
		.filter(Boolean)
		.map((s) => {
			const i = s.indexOf(':');
			return [s.slice(0, i).trim(), s.slice(i + 1).trim().replace(/\s+/g, ' ').replace(/ ?, ?/g, ', ')];
		});
}

// ---- the model against the module in Node.js ---------------------------------------------------
/** The call of the real module, with stubs of the elements and a live computed style. */
function real(/** @type {Call} */ c) {
	const el = (/** @type {Record<string, number> | undefined} */ rect) => ({ style: c.style, getTotalLength: () => c.length ?? 0, getBoundingClientRect: () => rect });
	const node = el(c.rect);
	/** @type {any} */ (globalThis).getComputedStyle = (/** @type {any} */ n) => new Proxy({}, { get: (_, p) => n.style[p] ?? '' });
	let config;
	try {
		if (c.fn === 'crossfade') {
			const [send, receive] = library.crossfade(/** @type {any} */ (c.defaults ?? {}));
			send(el(c.from), /** @type {any} */ ({ key: 1 }));
			config = receive(node, /** @type {any} */ ({ ...c.params, key: 1 }))();
		} else config = /** @type {any} */ (library)[c.fn](node, c.params);
	} catch {
		return { throws: true };
	}
	const style = c.style;
	node.style = c.later ?? style;
	const css = c.calls.map((x) => /** @type {any} */ (config).css(...x));
	return { config: /** @type {any} */ (config), css };
}

function sameValue(/** @type {any} */ modelled, /** @type {any} */ actual) {
	if (typeof modelled === 'object' && modelled !== null) {
		if ('num' in modelled) {
			const m = number(modelled.num);
			return typeof actual === 'number' && (Object.is(m, actual) || Math.abs(m - actual) <= 1e-12 * Math.max(1, Math.abs(actual)));
		}
		if ('str' in modelled) return actual === modelled.str;
		if ('fn' in modelled) return actual === fns[modelled.fn];
		if ('own' in modelled) return typeof actual === 'function' && !fns.includes(actual);
	}
	return modelled === encodeValue(actual);
}

/** The results of the model for a list of calls, compared with the module. */
function results(/** @type {Call[]} */ calls) {
	const outs = model({ batch: calls.map(inputOf) });
	calls.forEach((c, i) => {
		const out = outs[i];
		const r = real(c);
		const fail = (/** @type {string} */ what, /** @type {any} */ a, /** @type {any} */ b) => {
			throw new Error(`${what} of ${c.fn} differs for ${jsObject(c.params ?? {})} and ${JSON.stringify(c)}:\nmodel     ${JSON.stringify(a)}\nreference ${JSON.stringify(b)}`);
		};
		if (out.throws || r.throws) {
			if (!out.throws || !r.throws) fail('throwing', out.throws, r.throws);
			return;
		}
		if (out.keys.join() !== Object.keys(r.config).join()) fail('the list of keys', out.keys, Object.keys(r.config));
		for (const k of ['delay', 'duration', 'easing']) if (!sameValue(out[k], r.config[k])) fail(k, out[k], String(r.config[k]));
		if (typeof r.config.easing === 'function') SAMPLES.forEach((t, j) => sameValue(out.samples[j], r.config.easing(t)) || fail(`easing(${t})`, out.samples[j], r.config.easing(t)));
		out.css.forEach((/** @type {string} */ s, /** @type {number} */ j) => {
			if (s !== /** @type {any} */ (r.css)[j]) fail('css', s, /** @type {any} */ (r.css)[j]);
			if (out.decls) {
				const a = JSON.stringify(decls(s));
				const b = JSON.stringify(decls(out.decls[j].map((/** @type {[string, string]} */ d) => d.join(':')).join(';')));
				if (a !== b) fail('the declaration list', b, a);
			}
		});
	});
	return outs;
}

/** The parameters of each function besides delay, duration and easing. */
const FUNCTIONS = /** @type {Record<string, string[]>} */ ({ fade: [], blur: ['amount', 'opacity'], fly: ['x', 'y', 'opacity'], slide: ['axis'], scale: ['start', 'opacity'], draw: ['speed'], crossfade: [] });
{
	let state = 21n;
	const random = () => {
		state = (state * 6364136223846793005n + 1442695040888963407n) & 0xffffffffffffffffn;
		return Number(state >> 11n) * 2 ** -53;
	};
	const pick = (/** @type {any[]} */ l) => l[Math.floor(random() * l.length)];
	const real01 = () => pick([0, 1, 0.5, random(), random(), random() * 1e-7]);
	const pools = /** @type {Record<string, () => any>} */ ({
		delay: () => pick([undefined, null, 0, 100, random() * 1000]),
		duration: () => pick([undefined, undefined, null, 0, 250, 'x', fns[2], random() * 1000]),
		easing: () => pick([undefined, null, ...fns]),
		amount: () => pick([undefined, null, 3, random() * 20, '4', '.5em', ' 1.5rem ', '12%', '-2.25vh', 'big', '1e2px', '5.px', '1.2.3q', '\u00a07px\ufeff', '']),
		x: () => pools.amount(),
		y: () => pools.amount(),
		opacity: () => pick([undefined, null, true, '0.5', '', 'x', 1, real01()]),
		start: () => pick([undefined, null, 1, real01(), -2]),
		axis: () => pick([undefined, null, 'x', 'y', 'z', 1]),
		speed: () => pick([undefined, null, 0, 0.5, random() * 3])
	});
	const length = () => pick(['auto', '0px', '10px', `${Math.round(random() * 1e4) / 100}px`, '']);
	const style = () => ({
		opacity: pick(['0', '1', '0.5', '', '1e-7', String(Math.round(random() * 1e6) / 1e6)]),
		transform: pick(['none', '', 'matrix(1, 0, 0, 1, 10, 20)', 'scale(2)']),
		filter: pick(['none', '', 'grayscale(1)']),
		height: length(), width: length(),
		...Object.fromEntries(['Top', 'Bottom', 'Left', 'Right'].flatMap((s) => [[`padding${s}`, length()], [`margin${s}`, length()], [`border${s}Width`, length()]])),
		strokeLinecap: pick(['butt', 'round', 'square']),
		strokeWidth: pick(['1px', '2.75px', 'none', '10px'])
	});
	const rect = () => ({ left: Math.round(random() * 500), top: random() * 100, width: pick([0, 40, 100 * random()]), height: pick([10, 25]) });
	/** @type {Call[]} */
	const calls = [];
	for (const [fn, names] of Object.entries(FUNCTIONS)) {
		for (let i = 0; i < 100; i++) {
			const all = ['delay', 'duration', 'easing', ...names];
			const params = () => Object.fromEntries(all.filter(() => random() < 0.6).map((k) => [k, pools[k]()]));
			calls.push({
				fn, style: style(), later: style(), length: pick([0, 100, random() * 300]), rect: rect(), from: rect(),
				params: fn === 'crossfade' ? params() : i === 0 ? undefined : i === 1 ? null : params(),
				...(fn === 'crossfade' ? { defaults: params() } : {}),
				calls: [[0, 1], [1, 0], [random(), random()], [pick([-0, NaN, Infinity, 1e-9, 3, 1e21]), pick([-0, NaN, -Infinity, 1e-300, -2, 123456789])]]
			});
		}
	}
	results(calls);
}

// ---- tests ----------------------------------------------------------------------------------------
const kebab = (/** @type {string} */ s) => s.replace(/[A-Z]/g, (c) => '-' + c.toLowerCase());
const cssOf = (/** @type {Record<string, string>} */ style) => Object.entries(style).map(([k, v]) => `${kebab(k)}: ${v}`).join('; ');

/** @type {Map<string, string>} */
const files = new Map();
const PRELUDE = `// Generated by tools/lean-packages/21-stdlib-motion-03.js from the Lean model of svelte/transition
// (formal/lean/SvelteRender/Pkg21StdlibMotion03*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/** Functions given as parameters. */
const fns = ${FNS};
const SAMPLES = ${JSON.stringify(SAMPLES)};

/** An element of the document with an inline style, and stubs of what jsdom does not compute. */
function element(style, { length = 0, rect } = {}) {
	const node = document.createElement('div');
	node.style.cssText = style;
	node.setAttribute('style', style);
	node.getTotalLength = () => length;
	node.getBoundingClientRect = () => rect;
	document.body.append(node);
	return node;
}

/** The numbers of a text (odd positions) and the text between them. */
const split = (s) => s.split(/(-?(?:\\d+\\.?\\d*|\\.\\d+)(?:e[-+]?\\d+)?)/i);
/** The tolerance of sec-stdlib-motion-conventions. */
const close = (a, b) => Object.is(a, b) || Math.abs(a - b) <= 1e-9 * Math.max(1, Math.abs(b));

/** Compares the declarations of a css text: properties, order, text and units exactly, numbers with the tolerance. */
function sameDecls(assert, css, expected, message) {
	const actual = css.split(';').map((s) => s.trim()).filter(Boolean).map((s) => {
		const i = s.indexOf(':');
		return [s.slice(0, i).trim(), s.slice(i + 1).trim().replace(/\\s+/g, ' ').replace(/ ?, ?/g, ', ')];
	});
	const same = actual.length === expected.length && actual.every(([p, v], i) => {
		const a = split(v);
		const b = split(expected[i][1]);
		return p === expected[i][0] && a.length === b.length && a.every((s, j) => (j % 2 ? close(Number(s), Number(b[j])) : s === b[j]));
	});
	if (!same) assert.deepEqual(actual, expected, message);
}

/** The call of a row: the configuration. */
function call(module, fn, row) {
	const node = element(row.style, row);
	let config;
	if (fn === 'crossfade') {
		const [send, receive] = module.crossfade(row.defaults);
		send(element('', { rect: row.from }), { key: 1 });
		config = receive(node, { ...row.params, key: 1 })();
	} else config = row.omitted ? module[fn](node) : module[fn](node, row.params);
	// what the element looks like when css is called
	if (row.later !== undefined) node.setAttribute('style', row.later);
	return config;
}

/** The properties of a configuration. \`easing\` is the given value, or a list of values at SAMPLES. */
function sameConfig(assert, config, row, message) {
	assert.deepEqual(Object.keys(config), ['delay', 'duration', 'easing', 'css'], message);
	assert.ok(!('tick' in config), message + ': tick');
	assert.equal(typeof config.css, 'function', message + ': css');
	for (const k of ['delay', 'duration']) {
		const same = typeof row[k] === 'number' && typeof config[k] === 'number' ? close(config[k], row[k]) : config[k] === row[k];
		assert.ok(same, message + ': ' + k + ' is ' + String(config[k]) + ', not ' + String(row[k]));
	}
	if (!Array.isArray(row.easing)) assert.ok(config.easing === row.easing, message + ': easing is not the parameter');
	else SAMPLES.forEach((t, i) => assert.ok(close(config.easing(t), row.easing[i]), message + ': easing(' + t + ') is ' + config.easing(t) + ', not ' + row.easing[i]));
}
`;

const outValue = (/** @type {any} */ v) =>
	v === 'undefined' || v === 'null' ? v : typeof v === 'boolean' ? String(v) : 'num' in v ? js(number(v.num)) : 'str' in v ? JSON.stringify(v.str) : `fns[${v.fn}]`;

/** A row of a test as JavaScript source. */
function rowOf(/** @type {Call} */ c, /** @type {any} */ out, /** @type {boolean} */ config) {
	const fields = [`style: ${JSON.stringify(cssOf(c.style))}`];
	if (c.length !== undefined) fields.push(`length: ${c.length}`);
	if (c.rect) fields.push(`rect: ${jsObject(c.rect)}`, `from: ${jsObject(/** @type {any} */ (c.from))}`, `defaults: ${jsObject(c.defaults ?? {})}`);
	fields.push(c.omitted ? 'omitted: true' : `params: ${c.params ? jsObject(c.params) : String(c.params)}`);
	if (c.later) fields.push(`later: ${JSON.stringify(cssOf(c.later))}`);
	if (config) {
		const easing = out.easing === 'null' || 'fn' in out.easing ? outValue(out.easing) : `[${out.samples.map(outValue).join(', ')}]`;
		fields.push(`delay: ${outValue(out.delay)}`, `duration: ${outValue(out.duration)}`, `easing: ${easing}`);
	}
	const css = c.calls.map(([t, u], i) => {
		const expected = decls(out.decls ? out.decls[i].map((/** @type {[string, string]} */ d) => d.join(':')).join(';') : out.css[i]);
		return `[${js(t)}, ${js(u)}, ${JSON.stringify(expected)}]`;
	});
	return `\t{ ${fields.join(', ')},\n\t\tcss: [${css.join(', ')}] }`;
}

/** Writes a test: rows for one or more functions. */
function emit(/** @type {string} */ name, /** @type {string[]} */ spec, /** @type {string} */ description, /** @type {Record<string, Call[]>} */ groups, config = false) {
	const body = Object.entries(groups)
		.map(([fn, calls]) => {
			const outs = results(calls);
			return `${/^\w+$/.test(fn) ? fn : JSON.stringify(fn)}: [\n${calls.map((c, i) => rowOf(c, outs[i], config)).join(',\n')}\n]`;
		})
		.join(',\n');
	files.set(`${name}/main.svelte.js`, `export * from 'svelte/transition';\n`);
	files.set(
		`${name}/test.js`,
		`${PRELUDE}
/** The calls by function: \`css\` has the arguments and the expected declarations. */
const rows = {
${body}
};

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(description + ' (client only: the functions read computed styles of DOM elements)')},
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert }) {
		for (const [fn, list] of Object.entries(rows)) {
			list.forEach((row, i) => {
				const message = fn + ', row ' + i;
				const config = call(module, fn, row);
${config ? '\t\t\t\tsameConfig(assert, config, row, message);\n' : ''}				for (const [t, u, expected] of row.css) sameDecls(assert, config.css(t, u), expected, message + ', css(' + t + ', ' + u + ')');
			});
		}
	}
});
`
	);
}

/** Styles that give every function something to read. */
const STYLES = /** @type {Record<string, Record<string, string>>} */ ({
	fade: { opacity: '0.8' },
	blur: { opacity: '0.8', filter: 'grayscale(1)' },
	fly: { opacity: '0.8', transform: 'scale(2)' },
	slide: { opacity: '0.8', height: '40px', paddingTop: '2px', paddingBottom: '4px', marginTop: '6px', marginBottom: '8px', borderStyle: 'solid', borderTopWidth: '1px', borderBottomWidth: '3px', width: '80px', paddingLeft: '10px', paddingRight: '12px', marginLeft: '14px', marginRight: '16px', borderLeftWidth: '5px', borderRightWidth: '7px' },
	scale: { opacity: '0.8', transform: 'rotate(45deg)' },
	draw: { strokeLinecap: 'butt', strokeWidth: '4px' },
	crossfade: { opacity: '0.8', transform: 'scale(2)' }
});
const LATER = /** @type {Record<string, Record<string, string>>} */ ({
	fade: { opacity: '0.1' },
	blur: { opacity: '0.1', filter: 'none' },
	fly: { opacity: '0.1', transform: 'none' },
	slide: { ...STYLES.slide, opacity: '0.1', height: '1000px', paddingTop: '1000px', paddingBottom: '1000px', marginTop: '1000px', marginBottom: '1000px', borderTopWidth: '1000px', borderBottomWidth: '1000px' },
	scale: { opacity: '0.1', transform: 'none' },
	draw: { strokeLinecap: 'round', strokeWidth: '9px' },
	crossfade: { opacity: '0.1', transform: 'none' }
});
const GIVEN = /** @type {Record<string, any>} */ ({ delay: 150, duration: 1200, easing: fns[1], amount: '2rem', opacity: 0.25, x: 20, y: '10%', axis: 'x', start: 0.5, speed: 0.5 });
/** The fields that a call of a function needs besides the style and the parameters. */
const extra = (/** @type {string} */ fn) => ({
	...(fn === 'draw' ? { length: 100 } : {}),
	// at a distance of 50: Math.sqrt(50) * 30 is not a round number
	...(fn === 'crossfade' ? { rect: { left: 10, top: 20, width: 100, height: 40 }, from: { left: 40, top: 60, width: 50, height: 80 } } : {})
});

for (const [fn, names] of Object.entries(FUNCTIONS)) {
	const all = ['delay', 'duration', 'easing', ...names];
	const base = { fn, style: STYLES[fn], ...extra(fn), calls: /** @type {Array<[number, number]>} */ ([[0.25, 0.75]]) };
	/** @type {Call[]} */
	const rows = [];
	if (fn !== 'crossfade') rows.push({ ...base, omitted: true }, { ...base, params: undefined });
	rows.push({ ...base, params: {} }, { ...base, params: Object.fromEntries(all.map((k) => [k, undefined])) });
	for (const k of all) rows.push({ ...base, params: Object.fromEntries(all.map((x) => [x, x === k ? GIVEN[k] : undefined])) });
	rows.push({ ...base, params: Object.fromEntries(all.map((k) => [k, GIVEN[k]])) });
	rows.push({ ...base, params: Object.fromEntries(all.map((k) => [k, null])) });
	if (fn === 'crossfade') {
		// the defaults apply after the merge: a parameter `undefined` of the call hides the one of crossfade
		rows.push({ ...base, defaults: { delay: 70, duration: 300, easing: fns[1] }, params: { delay: undefined, duration: undefined, easing: undefined } });
	}
	emit(
		`defaults-${fn}`,
		['lib.transition.params-default', ...(fn === 'crossfade' ? ['lib.transition.crossfade.css'] : ['lib.transition.config-shape', `lib.transition.${fn}.config`])],
		`${fn}: the configuration without parameters, with undefined, {} and undefined parameters, with each parameter alone, with all of them, and with null, which is used as given`,
		{ [fn]: rows },
		true
	);
}

/** @type {Array<[number, number]>} */
const TU = [[0, 1], [0.25, 0.75], [1, 0], [0.7, 0.9]];
/** @type {Record<string, Call[]>} */
const CSS = {
	fade: [
		{ fn: 'fade', style: { opacity: '0.6' }, params: {}, calls: TU },
		{ fn: 'fade', style: { opacity: '1' }, params: {}, calls: TU },
		{ fn: 'fade', style: { opacity: '0' }, params: {}, calls: TU }
	],
	blur: [
		{ fn: 'blur', style: { opacity: '0.6', filter: 'none' }, params: {}, calls: TU },
		{ fn: 'blur', style: { opacity: '0.6', filter: 'grayscale(0.5) contrast(2)' }, params: { amount: 12, opacity: 0.25 }, calls: TU },
		{ fn: 'blur', style: { opacity: '1' }, params: { amount: 0, opacity: 1 }, calls: TU }
	],
	fly: [
		{ fn: 'fly', style: { opacity: '0.6', transform: 'none' }, params: { x: 40, y: -8 }, calls: TU },
		{ fn: 'fly', style: { opacity: '0.6', transform: 'rotate(45deg) scale(2)' }, params: { x: 5, opacity: 0.25 }, calls: TU },
		{ fn: 'fly', style: { opacity: '1' }, params: { y: 16, opacity: 1 }, calls: TU }
	],
	scale: [
		{ fn: 'scale', style: { opacity: '0.6', transform: 'none' }, params: { start: 0.2 }, calls: TU },
		{ fn: 'scale', style: { opacity: '0.6', transform: 'rotate(45deg) scale(2)' }, params: { start: 3, opacity: 0.25 }, calls: TU },
		{ fn: 'scale', style: { opacity: '1' }, params: { start: 1, opacity: 1 }, calls: TU }
	]
};
const WHAT = /** @type {Record<string, string>} */ ({
	fade: 'opacity t * o',
	blur: 'opacity o - od * u, then filter with the base filter and blur',
	fly: 'transform with the base transform and the translation, then opacity o - od * u',
	scale: 'transform with the base transform and scale(1 - sd * u), then opacity o - od * u'
});
// u is 0.9 for t = 0.7 in one of the calls, so an implementation that uses 1 - t for u, or the reverse, is found
for (const [fn, rows] of Object.entries(CSS)) emit(`css-${fn}`, [`lib.transition.${fn}.css`], `css of ${fn}: ${WHAT[fn]}, for several styles, parameters and arguments`, { [fn]: rows });

const LENGTHS = [7, -3.5, 0, '12', '-0.75', '0', '50%', '-6.5rem', '.5em', '1.25vh', ' 4vw ', '\t\n9px\u00a0', '  8  '];
/** @type {Array<[number, number]>} */
const HALF = [[0.5, 0.25]];
emit('unit-fly', ['lib.transition.css-unit'], 'fly: x and y as Numbers and Strings of a number alone (pixels), and as Strings with a unit, with white space around them', {
	fly: LENGTHS.map((x, i) => ({ fn: 'fly', style: { opacity: '1' }, params: { x, y: LENGTHS[(i + 5) % LENGTHS.length] }, calls: HALF }))
});
emit('unit-blur', ['lib.transition.css-unit'], 'blur: amount as a Number and as a String of a number alone (pixels), and as a String with a unit, with white space around it', {
	blur: LENGTHS.map((amount) => ({ fn: 'blur', style: { opacity: '1' }, params: { amount }, calls: HALF }))
});

emit(
	'computed-at-call',
	['lib.transition.computed-at-call'],
	'the css functions of all functions of the module keep the computed styles of the time of the call, although every style that they read has changed before css is called',
	Object.fromEntries(Object.keys(FUNCTIONS).map((fn) => [fn, [{ fn, style: STYLES[fn], ...extra(fn), params: {}, later: LATER[fn], calls: /** @type {Array<[number, number]>} */ ([[0, 1], [0.25, 0.75], [1, 0]]) }]]))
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
