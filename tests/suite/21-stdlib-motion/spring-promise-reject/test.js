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
	spec: ["lib.motion.spring.promise-reject"],
	description: "Calling set again rejects the pending promise of the previous set with an Error (also for an instant set) (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		const s = new module.Spring(0);
		const p1 = s.set(10);
		raf.tick(16);
		const p2 = s.set(20);
		let reason;
		p1.catch((e) => (reason = e));
		assert.equal(await promiseState(p1), 'rejected');
		assert.ok(reason instanceof Error);
		const p3 = s.set(5, { instant: true });
		assert.equal(await promiseState(p2), 'rejected');
		assert.equal(await promiseState(p3), 'fulfilled');
	},
});
