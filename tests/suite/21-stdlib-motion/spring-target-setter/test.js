import { defineTest } from '#harness';

/** Advances the clock frame by frame (every 16 ms from `from`) while `more()` is true; returns the last time. */
function runFrames(raf, from, each, more, limit = 2000) {
	let t = from;
	for (let i = 0; more(); i++) {
		if (i > limit) throw new Error('did not settle');
		t += 16;
		raf.tick(t);
		each(t, i);
	}
	return t;
}

export default defineTest({
	spec: ["lib.motion.spring.target-setter"],
	description: "Assigning target behaves as set(value): target changes synchronously and current follows in the same frames (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const a = new module.Spring(0);
		const b = new module.Spring(0);
		a.target = 10;
		b.set(10);
		assert.equal(a.target, 10);
		assert.equal(a.current, 0);
		runFrames(
			raf,
			0,
			() => assert.equal(a.current, b.current),
			() => a.current !== 10 || b.current !== 10
		);
	},
});
