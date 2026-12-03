import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.interpolate.type-mismatch"],
	description: "Values of different types (typeof, or Array vs non-Array) throw an Error from the first frame of the movement (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const tw = new module.Tween(0, { duration: 100 });
		tw.set('1');
		assert.equal(tw.target, '1');
		assert.throws(() => raf.tick(10), Error);
		tw.set(0, { duration: 0 });
		const arr = new module.Tween([1], { duration: 100 });
		arr.set({ 0: 1 });
		assert.throws(() => raf.tick(20), Error);
		arr.set([1], { duration: 0 });
		// nested mismatch
		const nested = new module.Tween({ a: 1 }, { duration: 100 });
		nested.set({ a: 'x' });
		assert.throws(() => raf.tick(30), Error);
		nested.set({ a: 1 }, { duration: 0 });
		// frame tasks run again afterwards
		const ok = new module.Tween(0, { duration: 10 });
		ok.set(1);
		raf.tick(40);
		raf.tick(50);
		assert.equal(ok.current, 1);
	},
});
