import { defineTest } from '#harness';

const EPS = 1e-9;
/** Number comparison with the rounding tolerance of the chapter conventions. */
function close(assert, actual, expected, message = '') {
	if (Number.isNaN(expected)) return assert.ok(Number.isNaN(actual), message + ': expected NaN, got ' + actual);
	assert.equal(typeof actual, 'number', message + ': not a number: ' + actual);
	assert.ok(
		Math.abs(actual - expected) <= EPS * Math.max(1, Math.abs(expected)),
		message + ': ' + actual + ' is not ' + expected
	);
}
// The formulas of the svelte/easing clause, transcribed from the specification tables.
const PI = Math.PI;
function bounceOutSpec(t) {
	const t2 = t * t;
	if (t < 4 / 11) return 7.5625 * t2;
	if (t < 8 / 11) return 9.075 * t2 - 9.9 * t + 3.4;
	if (t < 9 / 10) return (4356 / 361) * t2 - (35442 / 1805) * t + 16061 / 1805;
	return 10.8 * t2 - 20.52 * t + 10.72;
}
const SPEC = {
	linear: (t) => t,
	quadIn: (t) => t * t,
	quadOut: (t) => -t * (t - 2),
	quadInOut: (t) => {
		const v = 2 * t;
		if (v < 1) return 0.5 * v * v;
		const w = v - 1;
		return -0.5 * (w * (w - 2) - 1);
	},
	cubicIn: (t) => t * t * t,
	cubicOut: (t) => {
		const f = t - 1;
		return f * f * f + 1;
	},
	cubicInOut: (t) => (t < 0.5 ? 4 * t * t * t : 0.5 * (2 * t - 2) ** 3 + 1),
	quartIn: (t) => t ** 4,
	quartOut: (t) => (t - 1) ** 3 * (1 - t) + 1,
	quartInOut: (t) => (t < 0.5 ? 8 * t ** 4 : -8 * (t - 1) ** 4 + 1),
	quintIn: (t) => t * t * t * t * t,
	quintOut: (t) => {
		const f = t - 1;
		return f * f * f * f * f + 1;
	},
	quintInOut: (t) => {
		const v = 2 * t;
		if (v < 1) return 0.5 * v * v * v * v * v;
		const w = v - 2;
		return 0.5 * (w * w * w * w * w + 2);
	},
	sineIn: (t) => {
		const v = Math.cos(t * PI * 0.5);
		return Math.abs(v) < 1e-14 ? 1 : 1 - v;
	},
	sineOut: (t) => Math.sin((t * PI) / 2),
	sineInOut: (t) => -0.5 * (Math.cos(PI * t) - 1),
	expoIn: (t) => (t === 0 ? t : 2 ** (10 * (t - 1))),
	expoOut: (t) => (t === 1 ? t : 1 - 2 ** (-10 * t)),
	expoInOut: (t) =>
		t === 0 || t === 1 ? t : t < 0.5 ? 0.5 * 2 ** (20 * t - 10) : -0.5 * 2 ** (10 - 20 * t) + 1,
	circIn: (t) => 1 - Math.sqrt(1 - t * t),
	circOut: (t) => {
		const f = t - 1;
		return Math.sqrt(1 - f * f);
	},
	circInOut: (t) => {
		const v = 2 * t;
		if (v < 1) return -0.5 * (Math.sqrt(1 - v * v) - 1);
		const w = v - 2;
		return 0.5 * (Math.sqrt(1 - w * w) + 1);
	},
	backIn: (t) => {
		const s = 1.70158;
		return t * t * ((s + 1) * t - s);
	},
	backOut: (t) => {
		const s = 1.70158;
		const f = t - 1;
		return f * f * ((s + 1) * f + s) + 1;
	},
	backInOut: (t) => {
		const s = 1.70158 * 1.525;
		const v = 2 * t;
		if (v < 1) return 0.5 * (v * v * ((s + 1) * v - s));
		const w = v - 2;
		return 0.5 * (w * w * ((s + 1) * w + s) + 2);
	},
	elasticIn: (t) => Math.sin((13 * t * PI) / 2) * 2 ** (10 * (t - 1)),
	elasticOut: (t) => Math.sin((-13 * (t + 1) * PI) / 2) * 2 ** (-10 * t) + 1,
	elasticInOut: (t) =>
		t < 0.5
			? 0.5 * Math.sin(((13 * PI) / 2) * 2 * t) * 2 ** (10 * (2 * t - 1))
			: 0.5 * Math.sin(((-13 * PI) / 2) * (2 * t)) * 2 ** (-10 * (2 * t - 1)) + 1,
	bounceOut: bounceOutSpec,
	bounceIn: (t) => 1 - bounceOutSpec(1 - t),
	bounceInOut: (t) => (t < 0.5 ? 0.5 * (1 - bounceOutSpec(1 - 2 * t)) : 0.5 * bounceOutSpec(2 * t - 1) + 0.5)
};
// Sample points: a grid over [0, 1], the branch boundaries of the piecewise functions and their
// neighbours, and a few points outside [0, 1].
const SAMPLES = [];
for (let i = 0; i <= 40; i++) SAMPLES.push(i / 40);
for (const b of [0.5, 4 / 11, 8 / 11, 0.9, 0.1, 0.2, 0.25, 0.75]) SAMPLES.push(b, b - 1e-7, b + 1e-7);
SAMPLES.push(0.3333, 0.6667, 0.123456, 0.987654);
const ALL = Object.keys(SPEC);
// Inputs outside the range the implementation uses: the formulas are defined for every Number.
const INPUTS = [NaN, Infinity, -Infinity, -0, 1e6, -1e6, Number.MIN_VALUE, 1 - Number.EPSILON];
function same(assert, actual, expected, message) {
	if (Object.is(actual, expected) || actual === expected) return;
	if (Number.isNaN(expected)) return assert.ok(Number.isNaN(actual), message + ': expected NaN, got ' + actual);
	if (!Number.isFinite(expected)) return assert.equal(actual, expected, message);
	close(assert, actual, expected, message);
}
// For the elastic functions, the result at ±1e6 is the sign of a sine whose argument lies within
// one unit in the last place of a multiple of π, times a power of 2: when that power is infinite, a
// rounding difference (implementation-defined, Annex E) changes the sign of the result, so only
// "not NaN" is checked; when it vanishes, the result is still compared with the formula.
const ROUNDING_SENSITIVE = new Set(['elasticIn', 'elasticOut', 'elasticInOut']);
const LARGE = [1e6, -1e6];
function check(assert, module) {
	for (const name of ALL) {
		for (const t of INPUTS) {
			if (ROUNDING_SENSITIVE.has(name) && LARGE.includes(t) && !Number.isFinite(SPEC[name](t))) {
				const v = module[name](t);
				assert.equal(typeof v, 'number', name + '(' + t + ')');
				assert.ok(!Number.isNaN(v), name + '(' + t + ') is NaN');
				continue;
			}
			same(assert, module[name](t), SPEC[name](t), name + '(' + t + ')');
		}
		// every function maps NaN to NaN
		assert.ok(Number.isNaN(module[name](NaN)), name + '(NaN)');
	}
}

export default defineTest({
	spec: ["lib.easing.linear","lib.easing.quad","lib.easing.cubic","lib.easing.quart","lib.easing.quint","lib.easing.sine","lib.easing.expo","lib.easing.circ","lib.easing.back","lib.easing.elastic","lib.easing.bounce"],
	description: "Every easing function returns the value of its formula for NaN, infinities, -0, very large values and values next to 0 and 1",
	kind: "runtime",
	test({ module, assert }) {
		check(assert, module);
	},
	testServer({ module, assert }) {
		check(assert, module);
	},
});
