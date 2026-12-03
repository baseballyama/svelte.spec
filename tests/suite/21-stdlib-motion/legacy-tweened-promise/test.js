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
	spec: ["lib.motion.legacy.tweened.promise"],
	description: "The promise of set resolves after the last frame; the promise of a movement stopped by a later movement never settles (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		const store = module.tweened(0, { duration: 100 });
		const p1 = store.set(10);
		raf.tick(50);
		const p2 = store.set(20);
		raf.tick(60);
		raf.tick(150);
		assert.equal(await promiseState(p2), 'pending');
		raf.tick(151);
		assert.equal(await promiseState(p2), 'fulfilled');
		assert.equal(await promiseState(p1), 'pending');
	},
});
