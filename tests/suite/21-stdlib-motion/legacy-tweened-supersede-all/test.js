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
	description: "When a movement of a tweened store starts it stops every earlier movement, including one still running while the set after it was in its delay (expected failure of the reference) (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		try {
			const store = module.tweened(0, { duration: 1000 });
			let v;
			const unsubscribe = store.subscribe((x) => (v = x));
			const a = store.set(100);
			raf.tick(10);
			store.set(-100, { delay: 5000 });
			const c = store.set(0, { duration: 50 });
			for (const t of [20, 40, 70]) raf.tick(t);
			assert.equal(v, 0);
			assert.equal(await promiseState(c), 'fulfilled');
			for (const t of [200, 500, 1011, 2000]) {
				raf.tick(t);
				assert.equal(v, 0, 'at ' + t);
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
