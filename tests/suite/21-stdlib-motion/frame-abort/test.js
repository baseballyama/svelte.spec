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
	spec: ["lib.motion.frame.abort"],
	description: "An aborted frame task (a tween superseded by a set with duration 0) is not called again and its promise is never settled (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		let calls = 0;
		const tw = new module.Tween(0, { duration: 100, interpolate: (a, b) => (t) => (calls++, a + t * (b - a)) });
		const p = tw.set(100);
		raf.tick(10);
		assert.equal(calls, 1);
		const q = tw.set(7, { duration: 0 });
		raf.tick(20);
		raf.tick(200);
		assert.equal(calls, 1);
		assert.equal(tw.current, 7);
		assert.equal(await promiseState(p), 'pending');
		assert.equal(await promiseState(q), 'fulfilled');
	},
});
