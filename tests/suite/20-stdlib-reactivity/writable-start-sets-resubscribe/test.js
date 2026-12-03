import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	let num = 0;
	const store = m.writable(num, (set) => set((num += 1)));
	const first = [];
	const second = [];
	store.subscribe((v) => first.push(v))();
	assert.deepEqual(first, [1]);
	const unsubscribe = store.subscribe((v) => second.push(v));
	assert.deepEqual(second, [2]);
	unsubscribe();
}

export default defineTest({
	spec: ['lib.store.writable.start-set', 'lib.store.writable.start', 'lib.store.writable.stop'],
	description: 'A start function that sets a new value each time the store starts: each first subscriber, also after a restart, is called once, with the value set by start (ported from tests/store "only calls subscriber once initially, including on resubscriptions")',
	kind: 'runtime',

	test: run,
	testServer: run
});
