import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const s = m.writable(0);
	const log = [];
	s.subscribe((v) => log.push(`run1 ${v}`), (...a) => log.push(`inv1 ${a.length}`));
	s.subscribe((v) => log.push(`run2 ${v}`), () => log.push('inv2'));
	s.subscribe((v) => log.push(`run3 ${v}`));
	log.length = 0;
	s.set(1);
	assert.deepEqual(log, ['inv1 0', 'inv2', 'run1 1', 'run2 1', 'run3 1']);
}

export default defineTest({
	spec: ["lib.store.writable.invalidate"],
	description: "set calls the invalidate callback of every subscriber before calling any run callback",
	kind: "runtime",

	test: run,
	testServer: run
});
