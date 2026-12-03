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
	spec: ["lib.motion.spring.undefined-current"],
	description: "When current is undefined, set behaves as an instant set",
	modes: ["client","server"],
	kind: "runtime",
	async test({ module, assert }) {
		const s = new module.Spring();
		assert.equal(s.current, undefined);
		const p = s.set(5);
		assert.equal(s.current, 5);
		assert.equal(s.target, 5);
		assert.equal(await promiseState(p), 'fulfilled');
	},
	testServer({ module, assert }) {
		const s = new module.Spring(undefined);
		s.set(5);
		assert.equal(s.current, 5);
	},
});
