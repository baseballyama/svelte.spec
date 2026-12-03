import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	let running = false;
	let tick = (v) => {};
	let add = (n) => {};
	const store = m.readable(undefined, (set, update) => {
		tick = set;
		running = true;
		add = (n) => update((value) => value + n);
		set(0);
		return () => {
			running = false;
		};
	});
	assert.equal(running, false);
	const values = [];
	const unsubscribe = store.subscribe((v) => values.push(v));
	assert.equal(running, true);
	tick(1);
	tick(2);
	add(3);
	add(4);
	tick(5);
	add(6);
	unsubscribe();
	assert.equal(running, false);
	tick(7);
	add(8);
	assert.deepEqual(values, [0, 1, 2, 5, 9, 5, 11]);
}

export default defineTest({
	spec: ['lib.store.readable', 'lib.store.writable.update', 'lib.store.writable.stop', 'lib.store.writable.idle-set'],
	description: 'The set and update functions passed to the start function of a readable store notify while it is started; after it stopped, calling them notifies no one (ported from tests/store "passes an optional update function")',
	kind: 'runtime',

	test: run,
	testServer: run
});
