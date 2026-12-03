import { defineTest } from '#harness';

const EPS = 1e-9;
/** Number comparison with the rounding tolerance of the chapter conventions. */
function close(assert, actual, expected, message = '') {
	if (Number.isNaN(expected)) return assert.ok(Number.isNaN(actual), message + ': expected NaN, got ' + actual);
	assert.equal(typeof actual, 'number', message + ': not a number: ' + actual);
	assert.ok(
		Math.abs(actual - expected) <= EPS * Math.max(1, Math.abs(expected)),
		message + ': ' + actual + ' is not ' + expected
	);
}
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
	spec: ["lib.motion.tween.delay","lib.motion.tween.supersede"],
	description: "During the delay of a new set the previous movement continues; when the new movement starts the previous one stops and its promise never settles (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		const tw = new module.Tween(0, { duration: 100 });
		const p = tw.set(100);
		raf.tick(20);
		close(assert, tw.current, 20);
		const q = tw.set(0, { delay: 50, duration: 400 });
		assert.equal(tw.target, 0);
		raf.tick(40);
		close(assert, tw.current, 40);
		raf.tick(60);
		close(assert, tw.current, 60);
		// the new movement starts at 70; its starting value is that of current when it starts
		// (60 or 70, depending on the implementation-defined order of frame tasks)
		raf.tick(70);
		raf.tick(170);
		const candidates = [60, 70].map((from) => from + (100 / 400) * (0 - from));
		assert.ok(candidates.some((c) => Math.abs(c - tw.current) < 1e-9), 'current ' + tw.current);
		raf.tick(471);
		assert.equal(tw.current, 0);
		assert.equal(await promiseState(q), 'fulfilled');
		assert.equal(await promiseState(p), 'pending');
	},
});
