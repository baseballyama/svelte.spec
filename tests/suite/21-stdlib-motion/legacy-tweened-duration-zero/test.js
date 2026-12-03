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
	spec: ["lib.motion.legacy.tweened.immediate"],
	description: "With duration 0 the tweened store is set synchronously, stops the running movement and returns a resolved promise (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		const store = module.tweened(0, { duration: 100 });
		let v;
		const unsubscribe = store.subscribe((x) => (v = x));
		const p1 = store.set(100);
		raf.tick(50);
		close(assert, v, 50);
		const p = store.set(5, { duration: 0 });
		assert.equal(v, 5);
		assert.equal(await promiseState(p), 'fulfilled');
		raf.tick(60);
		raf.tick(200);
		assert.equal(v, 5);
		// the promise of the stopped movement is never settled
		assert.equal(await promiseState(p1), 'pending');
		unsubscribe();
	},
});
