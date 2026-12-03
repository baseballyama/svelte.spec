import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.interpolate.null"],
	description: "Interpolating between an object and null throws an Error (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const a = new module.Tween({ x: 1 }, { duration: 100 });
		a.set(null);
		assert.throws(() => raf.tick(10), Error);
		a.set(null, { duration: 0 });
		const b = new module.Tween(null, { duration: 100 });
		b.set({ x: 1 });
		assert.throws(() => raf.tick(20), Error);
		b.set(null, { duration: 0 });
		const ok = new module.Tween(0, { duration: 10 });
		ok.set(1);
		raf.tick(30);
		raf.tick(40);
		assert.equal(ok.current, 1);
	},
});
