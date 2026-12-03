import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const a = m.writable(true);
	let bStarted = false;
	const b = m.derived(a, (_, __) => {
		bStarted = true;
		return () => {
			bStarted = false;
		};
	});
	const c = m.derived(a, ($a, set) => {
		if ($a) return b.subscribe(set);
	});
	const u = c.subscribe(() => {});
	assert.equal(bStarted, true);
	a.set(false);
	assert.equal(bStarted, false);
	u();
}

export default defineTest({
	spec: ["lib.store.derived.stopped"],
	description: "Stopping a derived store that is notified later in the same queue run does not re-run its callback",
	kind: "runtime",

	test: run,
	testServer: run
});
