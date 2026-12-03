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
	spec: ["lib.motion.legacy.tweened.update"],
	description: "update(fn) calls fn with the target value and the current value and sets the result",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const store = module.tweened(0, { duration: 100 });
		store.set(10);
		raf.tick(50);
		const calls = [];
		store.update((target, value) => (calls.push([target, value]), 1), { duration: 0 });
		assert.equal(calls.length, 1);
		assert.equal(calls[0][0], 10);
		close(assert, calls[0][1], 5);
		let v;
		store.subscribe((x) => (v = x))();
		assert.equal(v, 1);
	},
});
