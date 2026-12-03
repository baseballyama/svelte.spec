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
	spec: ["lib.motion.tween.target-setter"],
	description: "Assigning target behaves as set(value) with the constructor options (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const tw = new module.Tween(0, { duration: 100 });
		tw.target = 10;
		assert.equal(tw.target, 10);
		assert.equal(tw.current, 0);
		raf.tick(50);
		close(assert, tw.current, 5);
		raf.tick(101);
		assert.equal(tw.current, 10);
	},
});
