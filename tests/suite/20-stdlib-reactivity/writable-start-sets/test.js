import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const s = m.writable(0, (set) => {
		set(1);
		set(2);
	});
	const log = [];
	const u = s.subscribe((v) => log.push(v));
	assert.deepEqual(log, [2]);
	u();
}

export default defineTest({
	spec: ["lib.store.writable.start-set"],
	description: "A value set synchronously by start is the value passed to the first run, which is called once",
	kind: "runtime",

	test: run,
	testServer: run
});
