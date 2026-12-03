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
	spec: ["lib.motion.tween.frames"],
	description: "In each frame current is interpolator(easing((now - start) / duration)), with start = time of set + delay (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const ease = module.easing.cubicOut;
		raf.tick(7);
		const tw = new module.Tween(10, { duration: 200, delay: 30, easing: ease });
		tw.set(-30);
		const start = 37;
		for (const now of [20, 37, 50, 100, 150, 236, 237]) {
			raf.tick(now);
			const expected = now < start ? 10 : 10 + ease((now - start) / 200) * (-30 - 10);
			close(assert, tw.current, expected, 'at ' + now);
		}
		raf.tick(238);
		assert.equal(tw.current, -30);
	},
});
