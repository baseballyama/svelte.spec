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
	spec: ["lib.motion.legacy.tweened.frames"],
	description: "The tweened store moves as a Tween; options of set take precedence over the defaults of tweened (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		const ease = module.easing.quadIn;
		const store = module.tweened(0, { duration: 100, easing: ease });
		let v;
		const unsubscribe = store.subscribe((x) => (v = x));
		const p = store.set(10, { delay: 20 });
		raf.tick(10);
		assert.equal(v, 0);
		raf.tick(70);
		close(assert, v, 10 * ease(0.5));
		raf.tick(120);
		close(assert, v, 10);
		raf.tick(121);
		assert.equal(v, 10);
		assert.equal(await promiseState(p), 'fulfilled');
		// duration function and interpolate option
		const calls = [];
		store.set(20, {
			duration: (a, b) => (calls.push(['duration', a, b]), 50),
			interpolate: (a, b) => (calls.push(['interpolate', a, b]), (t) => a + t * (b - a))
		});
		raf.tick(146);
		assert.deepEqual(calls, [['interpolate', 10, 20], ['duration', 10, 20]]);
		close(assert, v, 10 + ease(0.5) * 10);
		raf.tick(200);
		assert.equal(v, 20);
		unsubscribe();
	},
});
