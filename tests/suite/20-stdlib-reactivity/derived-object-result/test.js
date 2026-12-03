import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const arr = [0];
	const n = m.writable(1);
	const d = m.derived(n, (v) => {
		arr[0] = v;
		return arr;
	});
	const seen = [];
	const u = d.subscribe((v) => seen.push(v[0]));
	n.set(2);
	n.set(3);
	u();
	assert.deepEqual(seen, [1, 2, 3]);
}

export default defineTest({
	spec: ["lib.store.safe-not-equal"],
	description: "A derived store whose callback returns the same object notifies on every change",
	kind: "runtime",

	test: run,
	testServer: run
});
