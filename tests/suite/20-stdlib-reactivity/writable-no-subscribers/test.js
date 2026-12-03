import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	let starts = 0;
	const s = m.writable(0, () => {
		starts++;
	});
	s.set(5);
	s.update((v) => v + 1);
	assert.equal(starts, 0);
	assert.equal(m.get(s), 6);
	assert.equal(starts, 1);
}

export default defineTest({
	spec: ["lib.store.writable.idle-set"],
	description: "set without subscribers stores the value without calling start; the next subscriber receives it",
	kind: "runtime",

	test: run,
	testServer: run
});
