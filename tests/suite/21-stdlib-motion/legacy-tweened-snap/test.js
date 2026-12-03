import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.legacy.tweened.frames","lib.motion.interpolate.snap"],
	description: "A tweened store of a non-numeric value jumps to the target at the first frame of the movement (ported from tests/motion: updates non-numeric values immediately) (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const store = module.tweened(false);
		let v;
		const unsubscribe = store.subscribe((x) => (v = x));
		const t0 = raf.time;
		store.set(true, { duration: 100 });
		assert.equal(v, false);
		raf.tick(t0 + 1);
		assert.equal(v, true);
		raf.tick(t0 + 101);
		assert.equal(v, true);
		unsubscribe();
	},
});
