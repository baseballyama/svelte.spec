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
	spec: ["lib.motion.spring.settle","lib.motion.spring.promise"],
	description: "set with the current value starts no movement: the spring settles in the next frame, current keeps its value and the promise resolves (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		const s = new module.Spring(5);
		const p = s.set(5);
		assert.equal(await promiseState(p), 'pending');
		raf.tick(raf.time + 16);
		assert.equal(s.current, 5);
		assert.equal(await promiseState(p), 'fulfilled');
	},
});
