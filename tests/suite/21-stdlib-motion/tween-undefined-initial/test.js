import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.tween.duration-zero","lib.motion.interpolate.type-mismatch"],
	description: "A Tween whose current value is undefined has no immediate case: with duration 0 it is set synchronously, otherwise the first frame throws (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const a = new module.Tween(undefined, { duration: 0 });
		a.set(10);
		assert.equal(a.current, 10);
		const b = new module.Tween(undefined);
		b.set(10);
		assert.equal(b.current, undefined);
		assert.equal(b.target, 10);
		assert.throws(() => raf.tick(16), Error);
		assert.equal(b.current, undefined);
		// stop the throwing movement
		b.set(10, { duration: 0 });
		assert.equal(b.current, 10);
	},
});
