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
	spec: ["lib.motion.tween.of"],
	description: "Tween.of(fn, options) starts at fn(), sets target to the new fn() when its dependencies change, until the active effect is destroyed (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf, flushSync }) {
		const o = module.makeOf(module.Tween, 1, { duration: 100 });
		const tw = o.instance;
		assert.ok(tw instanceof module.Tween);
		assert.equal(tw.current, 1);
		raf.tick(1);
		o.setSource(11);
		flushSync();
		assert.equal(tw.target, 11);
		raf.tick(51);
		close(assert, tw.current, 6);
		raf.tick(102);
		assert.equal(tw.current, 11);
		o.destroy();
		o.setSource(20);
		flushSync();
		assert.equal(tw.target, 11);
	},
});
