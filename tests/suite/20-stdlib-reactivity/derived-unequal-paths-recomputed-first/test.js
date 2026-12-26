import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	/** The values that derived(order(a, b)) passes on when a is set to 2. */
	const values = (order, compute, subscribed) => {
		const a = m.writable(1);
		const b = m.derived(a, compute);
		if (subscribed) b.subscribe(() => {});
		const log = [];
		m.derived(order(a, b), (v) => v.join()).subscribe((v) => log.push(v));
		a.set(2);
		return log;
	};
	const double = (v) => v * 2;
	assert.deepEqual(values((a, b) => [a, b], double, false), ['1,2', '2,2', '2,4']);
	assert.deepEqual(values((a, b) => [a, b], double, true), ['1,2', '2,4']);
	assert.deepEqual(values((a, b) => [b, a], double, false), ['2,1', '4,2']);
	// a set that does not change b
	assert.deepEqual(values((a, b) => [a, b], (v) => v > 0, false), ['1,true', '2,true']);
}

export default defineTest({
	spec: ['lib.store.derived.unequal-paths', 'lib.store.derived.glitch-free'],
	description:
		'derived([a, b]) with b derived from a sees the old value of b only when b is recomputed after the notification of a: not when b had a subscriber before, when b comes first, or when b does not change',
	kind: 'runtime',

	test: run,
	testServer: run
});
