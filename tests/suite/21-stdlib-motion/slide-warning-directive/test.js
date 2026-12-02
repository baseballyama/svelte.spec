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
export default defineTest({
	spec: ["lib.transition.slide.warning"],
	description: "In development mode, transition:slide on an inline element emits transition_slide_display when the transition runs (not on the initial render, which plays no intro)",
	compileOptions: { dev: true },
	runtimeWarnings: ["transition_slide_display"],
	html: "<button>toggle</button><span>inline</span>",
	kind: "runtime",
	test({ target, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		raf.tick(20);
	},
});
