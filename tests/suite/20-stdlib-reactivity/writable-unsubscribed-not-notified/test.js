import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const count = m.writable(0);
	const values = [];
	const unsubscribe = count.subscribe((v) => values.push(v));
	count.set(1);
	count.update((n) => n + 1);
	unsubscribe();
	count.set(3);
	count.update((n) => n + 1);
	assert.deepEqual(values, [0, 1, 2]);
	assert.equal(m.get(count), 4);
}

export default defineTest({
	spec: ['lib.store.writable.set', 'lib.store.writable.update', 'lib.store.writable.idle-set'],
	description: 'After its unsubscriber was called, a subscriber is not called by set or update; the store keeps the values written (ported from tests/store "creates a writable store")',
	kind: 'runtime',

	test: run,
	testServer: run
});
