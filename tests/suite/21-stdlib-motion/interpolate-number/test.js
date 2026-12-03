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
/** Starts a 100 ms linear tween from a to b at the current time and returns current halfway and at the end. */
function midway(module, raf, a, b, extra = () => {}) {
	const tw = new module.Tween(a, { duration: 100 });
	const t0 = raf.time;
	tw.set(b);
	raf.tick(t0 + 50);
	const mid = tw.current;
	extra(tw, t0);
	raf.tick(t0 + 101);
	return [mid, tw.current, tw];
}

export default defineTest({
	spec: ["lib.motion.interpolate.number"],
	description: "Numbers are interpolated as a + t * (b - a) (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const tw = new module.Tween(0.1, { duration: 100 });
		tw.set(0.7);
		for (const now of [10, 30, 77]) {
			raf.tick(now);
			const t = now / 100;
			close(assert, tw.current, 0.1 + t * (0.7 - 0.1));
		}
		raf.tick(101);
		const [mid, end] = midway(module, raf, -4, 4);
		assert.equal(mid, 0);
		assert.equal(end, 4);
	},
});
