import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const s = m.writable(1);
	const r = m.readonly(s);
	assert.deepEqual(Object.keys(r), ['subscribe']);
	const log = [];
	const u = r.subscribe((v) => log.push(v));
	s.set(2);
	u();
	assert.deepEqual(log, [1, 2]);
	const custom = {
		value: 7,
		subscribe(fn) {
			fn(this.value);
			return () => {};
		}
	};
	const sub = m.readonly(custom).subscribe;
	assert.equal(m.get({ subscribe: sub }), 7);
}

export default defineTest({
	spec: ["lib.store.readonly"],
	description: "readonly returns an object with only subscribe, which subscribes to the original store",
	kind: "runtime",

	test: run,
	testServer: run
});
