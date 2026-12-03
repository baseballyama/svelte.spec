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
	spec: ["lib.motion.tween.end"],
	description: "At exactly start + duration current is interpolated; in the first frame after it, current is the target value itself and the promise resolves (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		const to = { x: 10 };
		const tw = new module.Tween({ x: 0 }, { duration: 100 });
		const p = tw.set(to);
		raf.tick(100);
		assert.deepEqual(tw.current, { x: 10 });
		assert.notEqual(tw.current, to);
		assert.equal(await promiseState(p), 'pending');
		raf.tick(101);
		assert.equal(tw.current, to);
		assert.equal(await promiseState(p), 'fulfilled');
	},
});
