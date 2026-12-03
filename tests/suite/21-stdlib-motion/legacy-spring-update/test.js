import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.legacy.spring.update"],
	description: "update(fn) calls fn with the target value and the current value and sets the result",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, raf }) {
		const store = module.spring(0);
		store.set(10);
		raf.tick(16);
		let current;
		store.subscribe((v) => (current = v))();
		const calls = [];
		store.update((target, value) => (calls.push([target, value]), 30), { hard: true });
		assert.deepEqual(calls, [[10, current]]);
		let v;
		store.subscribe((x) => (v = x))();
		assert.equal(v, 30);
		// the cancelled frame task ends at the next frame
		raf.tick(32);
		store.subscribe((x) => (v = x))();
		assert.equal(v, 30);
	},
});
