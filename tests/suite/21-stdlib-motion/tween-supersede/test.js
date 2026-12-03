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
	spec: ["lib.motion.tween.supersede"],
	description: "A movement started by a later set stops the previous one, whose promise is never settled (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		const tw = new module.Tween(0, { duration: 100 });
		const p = tw.set(100);
		raf.tick(50);
		const q = tw.set(0);
		raf.tick(60);
		// the second movement starts at the first frame (time 60) from the value 50
		raf.tick(100);
		// the starting value is 50 or 60, depending on the implementation-defined order of frame tasks
		const candidates = [50, 60].map((from) => from + ((100 - 50) / 100) * (0 - from));
		assert.ok(candidates.some((c) => Math.abs(c - tw.current) < 1e-9), 'current ' + tw.current);
		assert.equal(tw.target, 0);
		raf.tick(151);
		assert.equal(tw.current, 0);
		assert.equal(await promiseState(p), 'pending');
		assert.equal(await promiseState(q), 'fulfilled');
	},
});
