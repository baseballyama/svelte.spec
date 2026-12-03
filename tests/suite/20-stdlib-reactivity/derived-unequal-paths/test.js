import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const a = m.writable(1);
	const b = m.derived(a, (v) => v * 2);
	const log = [];
	const u = m.derived([a, b], (v) => v.join(',')).subscribe((v) => log.push(v));
	a.set(2);
	u();
	assert.deepEqual(log, ['1,2', '2,2', '2,4']);
}

export default defineTest({
	spec: ['lib.store.derived.unequal-paths'],
	description: 'derived([a, b]) with b derived from a calls fn first with the new value of a and the old value of b, then with both new values',
	kind: 'runtime',

	test: run,
	testServer: run
});
