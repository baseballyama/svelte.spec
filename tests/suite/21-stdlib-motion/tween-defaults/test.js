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
	spec: ["lib.motion.tween.defaults","lib.motion.tween.set-target","lib.motion.tween.end"],
	description: "A Tween starts at its value; set moves current linearly over 400 ms in frames, then to the target (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		const value = { a: 1 };
		const t0 = new module.Tween(value);
		assert.equal(t0.current, value);
		assert.equal(t0.target, value);
		assert.throws(() => module.Tween(1), TypeError);
		const tw = new module.Tween(0);
		const p = tw.set(100);
		assert.equal(tw.target, 100);
		assert.equal(tw.current, 0);
		raf.tick(100);
		close(assert, tw.current, 25);
		raf.tick(300);
		close(assert, tw.current, 75);
		raf.tick(400);
		close(assert, tw.current, 100);
		assert.equal(await promiseState(p), 'pending');
		raf.tick(401);
		assert.equal(tw.current, 100);
		assert.equal(await promiseState(p), 'fulfilled');
	},
	testServer({ module, assert }) {
		const tw = new module.Tween(3);
		assert.equal(tw.current, 3);
		assert.equal(tw.target, 3);
		tw.set(4, { duration: 0 });
		assert.equal(tw.current, 4);
	},
});
