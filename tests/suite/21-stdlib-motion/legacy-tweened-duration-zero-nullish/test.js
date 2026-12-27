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
	description: "A set with duration 0 while the value is null sets the value but does not stop the running movement, whose promise is fulfilled at its end (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		const store = module.tweened(0, { duration: 100, interpolate: (a, b) => (t) => (t < 0.5 ? a : b) });
		let v;
		const unsubscribe = store.subscribe((x) => (v = x));
		const p1 = store.set(null);
		raf.tick(60);
		assert.equal(v, null);
		const p2 = store.set(5, { duration: 0 });
		assert.equal(v, 5);
		assert.equal(await promiseState(p2), 'fulfilled');
		assert.equal(await promiseState(p1), 'pending');
		raf.tick(80);
		assert.equal(v, null);
		raf.tick(101);
		assert.equal(v, null);
		assert.equal(await promiseState(p1), 'fulfilled');
		unsubscribe();
	},
});
