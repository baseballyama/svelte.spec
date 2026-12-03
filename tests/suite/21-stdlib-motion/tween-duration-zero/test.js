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
	spec: ["lib.motion.tween.duration-zero"],
	description: "With duration 0, set changes current synchronously, stops the running movement and returns a resolved promise",
	modes: ["client","server"],
	kind: "runtime",
	async test({ module, assert, raf }) {
		const tw = new module.Tween(0, { duration: 100 });
		const p1 = tw.set(100);
		raf.tick(50);
		close(assert, tw.current, 50);
		const p = tw.set(7, { duration: 0 });
		assert.equal(tw.current, 7);
		assert.equal(tw.target, 7);
		assert.equal(await promiseState(p), 'fulfilled');
		raf.tick(60);
		raf.tick(200);
		assert.equal(tw.current, 7);
		// the promise of the stopped movement is never settled
		assert.equal(await promiseState(p1), 'pending');
	},
	testServer({ module, assert }) {
		const tw = new module.Tween(0, { duration: 0 });
		tw.set(5);
		assert.equal(tw.current, 5);
	},
});
