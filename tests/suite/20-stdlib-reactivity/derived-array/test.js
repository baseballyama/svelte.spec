import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const a = m.writable(1);
	const b = m.readable('x');
	const d = m.derived([a, b], (values) => JSON.stringify(values));
	const log = [];
	const u = d.subscribe((v) => log.push(v));
	a.set(2);
	assert.deepEqual(log, ['[1,"x"]', '[2,"x"]']);
	u();
	assert.equal(m.get(m.derived([], (v) => Array.isArray(v) && v.length)), 0);
	assert.equal(m.get(m.derived([a], (v) => JSON.stringify(v))), '[2]');
}

export default defineTest({
	spec: ["lib.store.derived.array"],
	description: "A derived store of an array of stores passes an array of their values; an empty array is allowed",
	kind: "runtime",

	test: run,
	testServer: run
});
