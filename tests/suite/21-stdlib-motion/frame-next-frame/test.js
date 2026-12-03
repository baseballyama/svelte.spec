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
export default defineTest({
	spec: ["lib.motion.frame.next-frame"],
	description: "Frame task callbacks are not called synchronously, and are called in the next animation frame with the current time (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const fractions = [];
		raf.tick(5);
		const tw = new module.Tween(0, { duration: 100, easing: (x) => (fractions.push(x), x) });
		tw.set(100);
		assert.deepEqual(fractions, []);
		assert.equal(tw.current, 0);
		raf.tick(35);
		// start = 5, now = 35: the elapsed fraction is 0.3
		assert.deepEqual(fractions, [0.3]);
		close(assert, tw.current, 30);
		raf.tick(200);
		assert.equal(tw.current, 100);
	},
});
