import { defineTest } from '#harness';

/** Settles after a macrotask: 'pending', 'fulfilled' or 'rejected'. */
async function promiseState(p) {
	let state = 'pending';
	p.then(
		() => (state = 'fulfilled'),
		() => (state = 'rejected')
	);
	await new Promise((r) => setTimeout(r, 0));
	return state;
}

export default defineTest({
	spec: ["lib.motion.legacy.tweened.store","lib.motion.legacy.tweened.immediate"],
	description: "tweened() returns a store with subscribe, set and update; set is immediate for an undefined or null value",
	modes: ["client","server"],
	kind: "runtime",
	async test({ module, assert }) {
		const store = module.tweened();
		for (const m of ['subscribe', 'set', 'update']) assert.equal(typeof store[m], 'function');
		const values = [];
		const unsubscribe = store.subscribe((v) => values.push(v));
		assert.deepEqual(values, [undefined]);
		const p = store.set(3);
		assert.deepEqual(values, [undefined, 3]);
		assert.equal(await promiseState(p), 'fulfilled');
		unsubscribe();
		const n = module.tweened(null);
		const nv = [];
		n.subscribe((v) => nv.push(v));
		n.set(4);
		assert.deepEqual(nv, [null, 4]);
	},
	testServer({ module, assert }) {
		const store = module.tweened(2);
		const values = [];
		store.subscribe((v) => values.push(v))();
		assert.deepEqual(values, [2]);
	},
});
