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
	spec: ["lib.motion.legacy.spring.soft"],
	description: "A set that sets the value synchronously does not read soft: the inverse mass stays 1 for the next movement (client only: frame tasks run in animation frames, which only exist in the browser)",
	kind: "runtime",
	modes: ["client"],
	async test({ module, assert, raf }) {
		const run = async (options, value, opts, configure = () => {}) => {
			const store = module.spring(value, options);
			let v;
			const unsubscribe = store.subscribe((x) => (v = x));
			assert.equal(await promiseState(store.set(10, opts)), 'fulfilled');
			assert.equal(v, 10);
			configure(store);
			const t = raf.time;
			store.set(0);
			raf.tick(t + 16);
			unsubscribe();
			return v;
		};
		const options = { stiffness: 0.4, damping: 0.3 };
		// inverse mass 1: 10 - (0.4 * 10) * 0.96; it would be about 9.9 after a soft movement
		close(assert, await run(options, 0, { hard: true, soft: true }), 6.16);
		close(assert, await run(options, null, { soft: true }), 6.16);
		close(
			assert,
			await run({ stiffness: 1, damping: 1 }, 0, { soft: true }, (store) => Object.assign(store, options)),
			6.16
		);
	},
});
