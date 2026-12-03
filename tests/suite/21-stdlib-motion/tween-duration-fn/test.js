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
	spec: ["lib.motion.tween.duration-fn"],
	description: "A duration function is called at the first frame at or after the start time with current and the target (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const calls = [];
		const tw = new module.Tween(0, {
			duration: (from, to) => {
				calls.push([from, to, raf.time]);
				return 100;
			}
		});
		tw.set(10, { delay: 50 });
		raf.tick(20);
		assert.deepEqual(calls, []);
		raf.tick(60);
		assert.deepEqual(calls, [[0, 10, 60]]);
		close(assert, tw.current, 1);
		raf.tick(100);
		assert.equal(calls.length, 1);
		close(assert, tw.current, 5);
		raf.tick(151);
		assert.equal(tw.current, 10);
	},
});
