import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const log = [];
	const a = m.writable(0);
	const d = m.derived(a, (x) => {
		log.push(`fn ${x}, a is ${m.get(a)}`);
		return x;
	});
	const u1 = a.subscribe((v) => {
		if (v === 1) a.set(2);
	});
	const u2 = d.subscribe((v) => log.push(`d ${v}`));
	a.set(1);
	assert.deepEqual(log, ['fn 0, a is 0', 'd 0', 'fn 1, a is 2', 'fn 2, a is 2', 'd 1', 'd 2']);
	u2();
	u1();
}

export default defineTest({
	spec: ['lib.store.derived.reentrant-write', 'sec-derivedstart'],
	description: 'When a subscriber of a dependency writes it again while the notifications of the earlier write are queued, the first delivered value clears the pending index: fn is called with the earlier value and then with the later one',
	kind: 'runtime',

	test: run,
	testServer: run
});
