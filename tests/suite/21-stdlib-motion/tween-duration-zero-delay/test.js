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
	spec: ["lib.motion.tween.duration-zero","lib.motion.legacy.tweened.immediate"],
	description: "A set whose duration is 0 is immediate even with a delay, for a Tween and a tweened store; a duration given by a function is not 0 and is not immediate (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		const tw = new module.Tween(0, { delay: 500 });
		const p = tw.set(9, { duration: 0 });
		assert.equal(tw.current, 9);
		assert.equal(await promiseState(p), 'fulfilled');
		const store = module.tweened(0, { duration: 0, delay: 500 });
		let v;
		const unsubscribe = store.subscribe((x) => (v = x));
		store.set(4);
		assert.equal(v, 4);
		unsubscribe();
		const fn = new module.Tween(0, { duration: () => 0 });
		fn.set(3);
		assert.equal(fn.current, 0);
		assert.equal(fn.target, 3);
		fn.set(3, { duration: 0 });
	},
});
