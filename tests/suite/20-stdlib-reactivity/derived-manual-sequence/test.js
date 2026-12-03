import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const number = m.writable(1);
	let calls = 0;
	const evens = m.derived(
		number,
		(n, set, update) => {
			calls++;
			if (n % 2 === 0) set(n);
			if (n % 4 === 0) update((v) => v * v);
		},
		0
	);
	const values = [];
	const unsubscribe = evens.subscribe((v) => values.push(v));
	for (const n of [2, 3, 4, 5, 6]) number.set(n);
	assert.deepEqual(values, [0, 2, 4, 16, 6]);
	for (const n of [7, 8, 9, 10]) number.set(n);
	assert.deepEqual(values, [0, 2, 4, 16, 6, 8, 64, 10]);
	unsubscribe();
	const after = calls;
	number.set(11);
	number.set(12);
	assert.deepEqual(values, [0, 2, 4, 16, 6, 8, 64, 10]);
	assert.equal(calls, after);
}

export default defineTest({
	spec: ['lib.store.derived.manual', 'lib.store.derived.lazy'],
	description: 'A derived store whose callback calls set and update conditionally delivers only the values it writes, starting with the initial value; after the last unsubscribe the callback is no longer called (ported from tests/store "passes optional set function" and "passes optional set and update functions")',
	kind: 'runtime',

	test: run,
	testServer: run
});
