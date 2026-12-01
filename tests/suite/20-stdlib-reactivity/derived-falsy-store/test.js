import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.derived.falsy"],
	description: "derived throws an Error when the store, or an element of the array, is falsy",
	kind: "runtime",

	test({ module: m, assert }) {
		assert.throws(() => m.derived(null, (v) => v), Error);
		assert.throws(() => m.derived(undefined, (v) => v), Error);
		assert.throws(() => m.derived([m.writable(1), null], (v) => v), Error);
		assert.throws(() => m.derived([m.writable(1), 0], (v) => v), Error);
	}
});
