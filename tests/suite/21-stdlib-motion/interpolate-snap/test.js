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
	spec: ["lib.motion.interpolate.snap"],
	description: "Different values of other types (strings, booleans) snap to the target at the first frame (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const tw = new module.Tween('a', { duration: 100 });
		const t0 = raf.time;
		tw.set('b');
		assert.equal(tw.current, 'a');
		raf.tick(t0 + 1);
		assert.equal(tw.current, 'b');
		raf.tick(t0 + 101);
		const [mid] = midway(module, raf, true, false);
		assert.equal(mid, false);
		const f = () => 1;
		const g = () => 2;
		const [midFn] = midway(module, raf, f, g);
		assert.equal(midFn, g);
	},
});
