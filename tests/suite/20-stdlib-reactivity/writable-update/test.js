import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const s = m.writable(2);
	const log = [];
	const u = s.subscribe((v) => log.push(v));
	const args = [];
	s.update((...a) => {
		args.push(a);
		return a[0] * 10;
	});
	assert.deepEqual(args, [[2]]);
	assert.deepEqual(log, [2, 20]);
	u();
}

export default defineTest({
	spec: ["lib.store.writable.update"],
	description: "update(fn) sets the result of calling fn with the current value",
	kind: "runtime",

	test: run,
	testServer: run
});
