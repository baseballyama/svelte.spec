#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-21-stdlib-motion-01) for the easing
 * functions (sec-svelte-easing) from the Lean model of SvelteStdlib/Pkg21StdlibMotion01*.lean: the
 * command `svelte-model easing-double`, which evaluates the tables of the clause in IEEE 754
 * double arithmetic with `run`, the function that the theorems are about.
 *
 * - easing-*: one test per function, at times from 0 to 1 (a grid, the switches of the pieces and
 *   doubles next to and near them, random doubles), outside that interval, and at NaN, the infinities
 *   and -0; for the functions without `Math` and `**` also at times up to 1e160, some of which overflow.
 *   The results are compared with the tolerance of sec-stdlib-motion-conventions; NaN and the
 *   infinities are compared exactly.
 * - exact-*: the results that the clause states to be exact, with ===.
 * - nan-circ: the last and the first doubles for which each circular function is a number and NaN.
 *
 * Before it writes a test, the script checks the model itself, and fails if
 * - a term of Pkg21StdlibMotion01Tables.lean is not the parsed cell of
 *   spec/21-stdlib-motion/01-easing.md (`table`) or the parsed function of
 *   node_modules/svelte/src/easing/index.js (`reference`), see lib/easing-ast.js;
 * - a result of `reference` is not bit for bit what that source returns in Node.js (for the
 *   functions that use Math.sin, Math.cos, Math.sqrt or `**`: within 1e-12);
 * - a result of `reference` does not conform to `table` (`Conforms`).
 *
 *   node tools/lean-packages/21-stdlib-motion-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import * as easing from 'svelte/easing';
import { sourceTerms, specTerms } from './lib/easing-ast.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-21-stdlib-motion-01');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const functions = /** @type {Record<string, (t: number) => number>} */ (/** @type {any} */ (easing));
const model = (/** @type {any} */ input) => JSON.parse(execFileSync(BIN, ['easing-double'], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));

// ---- the terms of the model against the files they transcribe ---------------------------------
{
	const terms = model({ terms: true });
	// `piD` of the model is the double of this literal; the comparison below would not see a small error
	if (Math.PI !== 3.1415926535897932) throw new Error('Math.PI is not the double of the model');
	const files = {
		table: specTerms(fs.readFileSync(path.join(ROOT, 'spec/21-stdlib-motion/01-easing.md'), 'utf8')),
		reference: sourceTerms(fs.readFileSync(path.join(ROOT, 'node_modules/svelte/src/easing/index.js'), 'utf8'))
	};
	for (const which of /** @type {const} */ (['table', 'reference'])) {
		const names = new Set([...Object.keys(terms[which]), ...Object.keys(files[which])]);
		for (const n of names)
			if (JSON.stringify(terms[which][n]) !== JSON.stringify(files[which][n]))
				throw new Error(`${which}: the term of ${n} in Pkg21StdlibMotion01Tables.lean is not that of the file:\n${terms[which][n]}\n${files[which][n]}`);
	}
}

// ---- Numbers ------------------------------------------------------------------------------------
const view = new DataView(new ArrayBuffer(8));
const bits = (/** @type {number} */ x) => (view.setFloat64(0, x), view.getBigUint64(0));
const fromBits = (/** @type {bigint} */ b) => (view.setBigUint64(0, b), view.getFloat64(0));
const above = (/** @type {number} */ x) => fromBits(bits(x) + (x > 0 ? 1n : -1n));
const below = (/** @type {number} */ x) => fromBits(bits(x) - (x > 0 ? 1n : -1n));

/** A Number in the notation of `easing-double`. */
function encode(/** @type {number} */ x) {
	if (!Number.isFinite(x)) return String(x);
	if (x === 0) return Object.is(x, -0) ? '-0' : '0';
	let e = 0;
	while (!Number.isInteger(x)) (x *= 2), e--;
	while (Math.abs(x) >= 2 ** 53) (x /= 2), e++;
	return [x, e];
}
function decode(/** @type {any} */ v) {
	if (typeof v === 'string') return v === '-0' ? -0 : Number(v);
	return Number(v[0]) * 2 ** v[1];
}
/** A Number as JavaScript source. */
const literal = (/** @type {number} */ x) => (Object.is(x, -0) ? '-0' : String(x));

/** A linear congruential generator, so that every run gives the same doubles. */
let state = 21n;
function random() {
	let b = 0n;
	for (let i = 0; i < 2; i++) {
		state = (state * 6364136223846793005n + 1442695040888963407n) & 0xffffffffffffffffn;
		b = (b << 32n) | (state >> 32n);
	}
	return Number(b >> 11n) * 2 ** -53;
}

// ---- the functions --------------------------------------------------------------------------------
const FAMILIES = {
	linear: ['linear'],
	quad: ['quadIn', 'quadOut', 'quadInOut'],
	cubic: ['cubicIn', 'cubicOut', 'cubicInOut'],
	quart: ['quartIn', 'quartOut', 'quartInOut'],
	quint: ['quintIn', 'quintOut', 'quintInOut'],
	sine: ['sineIn', 'sineOut', 'sineInOut'],
	expo: ['expoIn', 'expoOut', 'expoInOut'],
	circ: ['circIn', 'circOut', 'circInOut'],
	back: ['backIn', 'backOut', 'backInOut'],
	elastic: ['elasticIn', 'elasticOut', 'elasticInOut'],
	bounce: ['bounceOut', 'bounceIn', 'bounceInOut']
};
/** The functions that use functions of the host, and those whose `Math` functions need a moderate argument. */
const HOST = new Set(['cubicInOut', ...FAMILIES.quart, ...FAMILIES.sine, ...FAMILIES.expo, ...FAMILIES.circ, ...FAMILIES.elastic]);
const MATH = new Set([...FAMILIES.sine, ...FAMILIES.expo, ...FAMILIES.circ, ...FAMILIES.elastic]);

const SWITCHES = [4 / 11, 8 / 11, 9 / 10, 0.5, 1 - 4 / 11, 1 - 8 / 11, 1 - 9 / 10];
/** The last double for which `10.8 * t * t` is finite (`bounceMax` of Pkg21StdlibMotion01Bounce.lean). */
const BOUNCE_MAX = 5481606901961513 * 2 ** 458;

function times(/** @type {string} */ name) {
	const ts = [0, 1];
	for (let i = 1; i < 16; i++) ts.push(i / 16);
	// next to a switch, and at a distance at which the wrong piece of `bounceOut`, whose slope changes
	// there, is outside the tolerance (by a factor of 10 or more), so that a moved switch is found
	for (const s of SWITCHES) ts.push(below(s), s, above(s), s * (1 - 1e-8), s * (1 + 1e-8));
	ts.push(below(1), 1e-17, 5e-324);
	for (let i = 0; i < 16; i++) ts.push(random());
	// outside the interval from 0 to 1
	ts.push(-1e-17, above(1), -0.25, -0.5, -1, -2, 1.25, 1.5, 2, 3);
	for (let i = 0; i < 12; i++) ts.push(random() * 6 - 2.5);
	ts.push(-0, NaN, Infinity, -Infinity);
	if (!MATH.has(name)) ts.push(1e9, -1e9, 1e60, -1e60, 1e160, -1e160, 1e308, -1e308);
	if (name === 'bounceOut') ts.push(BOUNCE_MAX, above(BOUNCE_MAX));
	// 2 * t between 2 ** 53 and 2 ** 54, where 2 * t - 1 + 1 is not 2 * t
	if (name === 'elasticInOut') ts.push(2 ** 52 + 1, 2 ** 52 + 3);
	return ts;
}

/** The results of the tables, after the checks of the model described above. */
function values(/** @type {string} */ name, /** @type {number[]} */ ts) {
	const out = model({ fn: name, ts: ts.map(encode) });
	if (out.error) throw new Error(out.error);
	ts.forEach((t, i) => {
		const actual = functions[name](t);
		const modelled = decode(out.reference[i]);
		const same = HOST.has(name) && Number.isFinite(actual) ? Math.abs(actual - modelled) <= 1e-12 * Math.max(1, Math.abs(actual)) : Object.is(actual, modelled);
		if (!same) throw new Error(`${name}(${t}): the model computes ${modelled}, Node.js ${actual}`);
		if (!out.conforms[i]) throw new Error(`${name}(${t}): the reference term does not conform`);
	});
	return /** @type {number[]} */ (out.table.map(decode));
}

/** @type {Map<string, string>} */
const files = new Map();
const HEADER = `// Generated by tools/lean-packages/21-stdlib-motion-01.js from the Lean model of the easing functions
// (formal/lean/SvelteStdlib/Pkg21StdlibMotion01*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';
`;
function emit(/** @type {string} */ name, /** @type {string} */ spec, /** @type {string} */ description, /** @type {string} */ body) {
	files.set(`${name}/main.svelte.js`, `export * from 'svelte/easing';\n`);
	files.set(
		`${name}/test.js`,
		`${HEADER}
${body}
export default defineTest({
	spec: [${JSON.stringify(spec)}],
	description: ${JSON.stringify(description)},
	kind: 'runtime',
	test: ({ module, assert }) => check(module, assert),
	testServer: ({ module, assert }) => check(module, assert)
});
`
	);
}

const kebab = (/** @type {string} */ s) => s.replace(/[A-Z]/g, (c) => '-' + c.toLowerCase());
const list = (/** @type {Array<[number, number]>} */ rows) => `[\n${rows.map(([t, v]) => `\t[${literal(t)}, ${literal(v)}]`).join(',\n')}\n]`;

for (const [family, names] of Object.entries(FAMILIES)) {
	for (const name of names) {
		const ts = times(name);
		const vs = values(name, ts);
		emit(
			`easing-${kebab(name)}`,
			`lib.easing.${family}`,
			`${name} returns the values of its formula in double arithmetic, as the model computes them, at ${ts.length} arguments inside and outside the interval from 0 to 1, NaN and the infinities included`,
			`/** The argument, and the value of the formula in IEEE 754 double arithmetic. */
const rows = ${list(ts.map((t, i) => [t, vs[i]]))};

function check(module, assert) {
	for (const [t, value] of rows) {
		const actual = module.${name}(t);
		// the tolerance of sec-stdlib-motion-conventions
		const ok = Number.isFinite(value) ? Math.abs(actual - value) <= 1e-9 * Math.max(1, Math.abs(value)) : Object.is(actual, value);
		assert.ok(ok, '${name}(' + t + ') is ' + actual + ', not ' + value);
	}
}
`
		);
	}
}

/** The results that the clause states to be exact. */
const EXACT = {
	sine: [['sineIn', 0, 0], ['sineIn', 1, 1]],
	expo: [['expoIn', 0, 0], ['expoInOut', 0, 0], ['expoOut', 1, 1], ['expoInOut', 1, 1]]
};
for (const [family, rows] of Object.entries(EXACT)) {
	for (const [name, t, v] of /** @type {Array<[string, number, number]>} */ (rows)) if (values(name, [t])[0] !== v) throw new Error(`${name}(${t}) is not exact in the model`);
	emit(
		`exact-${family}`,
		`lib.easing.${family}`,
		`${rows.map(([name, t, v]) => `${name}(${t}) is exactly ${v}`).join(', ')}`,
		`const rows = ${JSON.stringify(rows)};

function check(module, assert) {
	for (const [name, t, value] of rows) assert.ok(module[name](t) === value, name + '(' + t + ') is ' + module[name](t) + ', not exactly ' + value);
}
`
	);
}

{
	// `circIn_nan`, `circOut_nan` and `circInOut_nan`: the arguments on both sides of each limit
	const limits = /** @type {Record<string, number[]>} */ ({
		circIn: [-1, above(-1), below(-1), 1, below(1), above(1)],
		circOut: [-(2 ** -53), above(-(2 ** -53)), 0, 2, above(2), -1e-300],
		circInOut: [-0.5, above(-0.5), below(-0.5), 1.5, below(1.5), above(1.5)]
	});
	const rows = Object.entries(limits).flatMap(([name, ts]) => values(name, ts).map((v, i) => /** @type {[string, number, boolean]} */ ([name, ts[i], Number.isNaN(v)])));
	for (const name of Object.keys(limits)) if (new Set(rows.filter((r) => r[0] === name).map((r) => r[2])).size !== 2) throw new Error(`${name}: no limit`);
	emit(
		'nan-circ',
		'lib.easing.circ',
		'circIn, circOut and circInOut are NaN for the arguments whose square root is of a negative number, up to the doubles next to the limits, and not for the others',
		`/** The function, its argument, and whether the result is NaN. */
const rows = [
${rows.map(([n, t, b]) => `\t['${n}', ${literal(t)}, ${b}]`).join(',\n')}
];

function check(module, assert) {
	for (const [name, t, nan] of rows) assert.equal(Number.isNaN(module[name](t)), nan, name + '(' + t + ')');
}
`
	);
}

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
