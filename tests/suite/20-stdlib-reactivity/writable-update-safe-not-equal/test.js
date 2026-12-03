import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const obj = {};
	let called = 0;
	const store = m.writable(obj);
	store.subscribe(() => {
		called += 1;
	});
	store.set(obj);
	assert.equal(called, 2);
	store.update((o) => o);
	assert.equal(called, 3);
	const n = m.writable(1);
	const log = [];
	n.subscribe((v) => log.push(v));
	n.update((v) => v);
	n.update((v) => v + 1);
	n.update(() => NaN);
	n.update(() => NaN);
	assert.deepEqual(log, [1, 2, NaN]);
}

export default defineTest({
	spec: ['lib.store.writable.update', 'lib.store.safe-not-equal'],
	description: 'update is subject to SafeNotEqual like set: returning the same object (or set with the same object) notifies, returning an equal primitive does not (ported from tests/store "does not assume immutable data")',
	kind: 'runtime',

	test: run,
	testServer: run
});
