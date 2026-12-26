import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const a = m.writable(0);
	const b = m.writable(0);
	const log = [];
	const d = m.derived([a, b], (values, set) => {
		log.push([...values]);
		return () => b.set(5);
	});
	const off = d.subscribe(() => {});
	a.set(1);
	assert.deepEqual(log, [
		[0, 0],
		[1, 0],
		[1, 5]
	]);
	off();
}

export default defineTest({
	spec: ['lib.store.derived.glitch-free', 'sec-derivedstart'],
	description:
		'When the cleanup function of a derived store writes a dependency, the recomputation that called it still calls the callback with the earlier value of that dependency, and again when the new value is delivered',
	kind: 'runtime',

	test: run,
	testServer: run
});
