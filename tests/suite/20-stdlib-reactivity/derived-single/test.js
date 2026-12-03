import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const a = m.writable(2);
	const args = [];
	const d = m.derived(a, (...x) => {
		args.push(x.length);
		return x[0] * 10;
	});
	const d2 = m.derived(a, (v, ...rest) => v + rest.length);
	const log = [];
	const u = d.subscribe((v) => log.push(v));
	a.set(3);
	assert.deepEqual(log, [20, 30]);
	assert.deepEqual(args, [3, 3]);
	assert.equal(m.get(d2), 5);
	u();
}

export default defineTest({
	spec: ["lib.store.derived.single","lib.store.derived.auto"],
	description: "A derived store of a single store passes its value; with a callback of fewer than two parameters the return value is the value",
	kind: "runtime",

	test: run,
	testServer: run
});
