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
	spec: ["lib.motion.interpolate.date"],
	description: "Dates are interpolated by time value, producing a new Date for each t (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const a = new Date(1000);
		const b = new Date(3000);
		const seen = [];
		const [mid, end] = midway(module, raf, a, b, (tw, t0) => {
			seen.push(tw.current);
			raf.tick(t0 + 75);
			seen.push(tw.current);
		});
		assert.ok(mid instanceof Date);
		assert.equal(mid.getTime(), 2000);
		assert.equal(seen[1].getTime(), 2500);
		assert.notEqual(seen[0], seen[1]);
		assert.notEqual(mid, a);
		assert.equal(end, b);
	},
});
