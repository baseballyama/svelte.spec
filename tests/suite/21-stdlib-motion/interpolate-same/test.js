import { defineTest } from '#harness';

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
	spec: ["lib.motion.interpolate.same"],
	description: "When the values are the same, or the first is NaN, the interpolator returns the first value (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const obj = { x: 1 };
		const [mid] = midway(module, raf, obj, obj);
		assert.equal(mid, obj);
		const [midNaN, endNaN] = midway(module, raf, NaN, 5);
		assert.ok(Number.isNaN(midNaN));
		assert.equal(endNaN, 5);
		const [midStr] = midway(module, raf, 'x', 'x');
		assert.equal(midStr, 'x');
	},
});
