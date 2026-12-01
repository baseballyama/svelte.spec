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
/** Parses CSS text into [property, value] pairs, normalizing insignificant white space. */
function decls(css) {
	return css
		.split(';')
		.map((s) => s.trim())
		.filter(Boolean)
		.map((s) => {
			const i = s.indexOf(':');
			const value = s
				.slice(i + 1)
				.trim()
				.replace(/\s+/g, ' ')
				.replace(/\s*,\s*/g, ', ')
				.replace(/\(\s+/g, '(')
				.replace(/\s+\)/g, ')');
			return [s.slice(0, i).trim(), value];
		});
}

export default defineTest({
	spec: ["lib.easing.sine","lib.easing.expo"],
	description: "sineIn, expoIn, expoOut and expoInOut return exact values at 0 and 1",
	kind: "runtime",
	test({ module, assert }) {
		assert.equal(module.sineIn(1), 1);
		assert.equal(module.sineIn(0), 0);
		assert.equal(module.expoIn(0), 0);
		assert.equal(module.expoInOut(0), 0);
		assert.equal(module.expoOut(1), 1);
		assert.equal(module.expoInOut(1), 1);
	},
});
