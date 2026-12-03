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
	spec: ["lib.motion.legacy.tweened.immediate"],
	description: "A set with duration 0 stops every earlier movement of a tweened store, including one still running while the set after it is in its delay (expected failure of the reference) (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		try {
			const store = module.tweened(0, { duration: 100 });
			let v;
			const unsubscribe = store.subscribe((x) => (v = x));
			const a = store.set(100);
			raf.tick(10);
			store.set(50, { delay: 1000 });
			store.set(7, { duration: 0 });
			assert.equal(v, 7);
			for (const t of [50, 500, 1200, 1500]) {
				raf.tick(t);
				assert.equal(v, 7, 'at ' + t);
			}
			assert.equal(await promiseState(a), 'pending');
			unsubscribe();
		} finally {
			// end every movement, so that no frame task is left for later tests
			raf.tick(raf.time + 100000);
			raf.tick(raf.time + 16);
		}
	},
});
