import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.legacy.spring.store","lib.motion.legacy.spring.params"],
	description: "spring() returns a store with subscribe, set, update and unclamped stiffness, damping, precision",
	modes: ["client","server"],
	kind: "runtime",
	test({ module, assert }) {
		const store = module.spring(3);
		for (const m of ['subscribe', 'set', 'update']) assert.equal(typeof store[m], 'function');
		assert.deepEqual([store.stiffness, store.damping, store.precision], [0.15, 0.8, 0.01]);
		const values = [];
		const unsubscribe = store.subscribe((v) => values.push(v));
		assert.deepEqual(values, [3]);
		store.set(4, { hard: true });
		assert.deepEqual(values, [3, 4]);
		store.set(4, { hard: true });
		assert.deepEqual(values, [3, 4]);
		unsubscribe();
		store.set(5, { hard: true });
		assert.deepEqual(values, [3, 4]);
		const custom = module.spring(0, { stiffness: 2, damping: -1, precision: 7 });
		assert.deepEqual([custom.stiffness, custom.damping, custom.precision], [2, -1, 7]);
	},
	testServer({ module, assert }) {
		const store = module.spring(3);
		const values = [];
		store.subscribe((v) => values.push(v))();
		assert.deepEqual(values, [3]);
		assert.deepEqual([store.stiffness, store.damping, store.precision], [0.15, 0.8, 0.01]);
	},
});
