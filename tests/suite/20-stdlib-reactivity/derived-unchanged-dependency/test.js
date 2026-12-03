import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const root = m.writable({ a: 0, b: 0 });
	const a = m.derived(root, (r) => `a${r.a}`);
	const b = m.derived([a, root], ([x, r]) => `b${r.b}${x}`);
	const log = [];
	const u = b.subscribe((v) => log.push(v));
	root.set({ a: 0, b: 1 });
	assert.deepEqual(log, ['b0a0', 'b1a0']);
	u();
}

export default defineTest({
	spec: ["lib.store.derived.glitch-free","lib.store.safe-not-equal"],
	description: "A dependency that is recomputed to an equal primitive does not block or duplicate the update of a shared descendant",
	kind: "runtime",

	test: run,
	testServer: run
});
