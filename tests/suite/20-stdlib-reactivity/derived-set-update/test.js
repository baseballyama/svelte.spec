import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
async function run({ module: m, assert }) {
	const a = m.writable(1);
	const d = m.derived(
		a,
		(v, set, update) => {
			if (v === 1) setTimeout(() => set('later'));
			else update((x) => `${x}+${v}`);
			return 'ignored';
		},
		'initial'
	);
	const log = [];
	const u = d.subscribe((v) => log.push(v));
	assert.deepEqual(log, ['initial']);
	await new Promise((r) => setTimeout(r, 5));
	a.set(2);
	assert.deepEqual(log, ['initial', 'later', 'later+2']);
	u();
	const none = m.derived(a, (v, set) => {});
	assert.equal(m.get(none), undefined);
}

export default defineTest({
	spec: ["lib.store.derived.manual"],
	description: "With two or more parameters the callback receives set and update; its return value is not the value; the initial value applies until set",
	kind: "runtime",

	test: run,
	testServer: run
});
