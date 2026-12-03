import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
async function run({ module: m, assert }) {
	const a = m.writable(1);
	const d = m.derived(a, (v, set) => {
		setTimeout(() => set(v * 10));
	}, 'init');
	const log = [];
	let u = d.subscribe((v) => log.push(v));
	await new Promise((r) => setTimeout(r, 5));
	u();
	a.set(2);
	u = d.subscribe((v) => log.push(v));
	await new Promise((r) => setTimeout(r, 5));
	u();
	assert.deepEqual(log, ['init', 10, 10, 20]);
}

export default defineTest({
	spec: ["lib.store.derived.restart"],
	description: "After the last unsubscribe, a new subscriber first receives the last value set, not the initial value",
	kind: "runtime",

	test: run,
	testServer: run
});
