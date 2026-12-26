import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const a = m.writable(0);
	const y = m.derived(a, (v) => v + 10);
	const once = m.derived(a, (v, set) => set(v));
	const twice = m.derived(a, (v, set) => {
		set(v);
		set(v + 1);
	});
	const log = [];
	const off = [
		m.derived([y, once], (v) => v.join()).subscribe((v) => log.push(v)),
		m.derived([y, twice], (v) => v.join()).subscribe((v) => log.push(v))
	];
	assert.deepEqual(log, ['10,0', '10,1']);
	log.length = 0;
	a.set(5);
	assert.deepEqual(log, ['15,5', '15,5', '15,6']);
	off.forEach((f) => f());
}

export default defineTest({
	spec: ['lib.store.derived.glitch-free'],
	description:
		'A derived store recomputes once for one set of the common dependency when each dependency sets its value once, and again for the second value of a dependency that sets two',
	kind: 'runtime',

	test: run,
	testServer: run
});
