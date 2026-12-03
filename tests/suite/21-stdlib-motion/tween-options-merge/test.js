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
	spec: ["lib.motion.tween.options-merge"],
	description: "Options of set take precedence over constructor options, which are read at every set (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const opts = { duration: 100 };
		const tw = new module.Tween(0, opts);
		tw.set(100, { duration: 200 });
		raf.tick(50);
		close(assert, tw.current, 25);
		raf.tick(300);
		assert.equal(tw.current, 100);
		opts.duration = 50;
		opts.easing = (x) => x * x;
		tw.set(0);
		raf.tick(325);
		close(assert, tw.current, 100 + 0.25 * -100);
		raf.tick(400);
		assert.equal(tw.current, 0);
		// a property of the set options whose value is undefined overrides the constructor option, and
		// then takes the default (duration 400, linear easing)
		tw.set(10, { duration: undefined, easing: undefined });
		raf.tick(500);
		close(assert, tw.current, 10 * (100 / 400));
		raf.tick(801);
		assert.equal(tw.current, 10);
	},
});
