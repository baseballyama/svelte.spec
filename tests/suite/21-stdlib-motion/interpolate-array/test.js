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
	spec: ["lib.motion.interpolate.array"],
	description: "Arrays are interpolated element by element over the indices of the second array, producing a new Array for each t (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const seen = [];
		const [mid] = midway(module, raf, [0, 5, 9], [10, 20], (tw, t0) => {
			seen.push(tw.current);
			raf.tick(t0 + 60);
			seen.push(tw.current);
		});
		assert.deepEqual(mid, [5, 12.5]);
		assert.deepEqual(seen[1], [6, 14]);
		assert.notEqual(seen[0], seen[1]);
		const [nested] = midway(module, raf, [[0], { a: 2 }], [[10], { a: 4 }]);
		assert.deepEqual(nested, [[5], { a: 3 }]);
	},
});
