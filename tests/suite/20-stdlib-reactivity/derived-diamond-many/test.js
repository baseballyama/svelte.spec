import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const root = m.writable(0);
	const stores = Array.from({ length: 33 }, (_, i) => (i === 0 || i === 32 ? m.derived(root, (v) => v) : m.readable('c')));
	const d = m.derived(stores, (v) => `${v[0]}:${v[32]}`);
	const log = [];
	const u = d.subscribe((v) => log.push(v));
	root.set(1);
	u();
	assert.deepEqual(log, ['0:0', '1:1']);
}

export default defineTest({
	spec: ["lib.store.derived.glitch-free"],
	description: "The glitch-free guarantee holds for a derived store of more than 32 stores (expected failure: the reference tracks pending dependencies in a 32-bit mask, sveltejs/svelte#18706, sveltejs/svelte#19273)",
	kind: "runtime",

	test: run,
	testServer: run
});
