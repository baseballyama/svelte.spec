import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.derived.falsy'],
	description:
		'derived throws an Error when an element of stores is explicitly undefined, whatever its position (a hole of a sparse array is implementation-defined)',
	kind: 'runtime',

	test({ module: m, assert }) {
		const a = m.writable(1);
		assert.throws(() => m.derived([undefined, a], (v) => v), Error);
		assert.throws(() => m.derived([a, undefined], (v) => v), Error);
		assert.throws(() => m.derived(Array.from([, a]), (v) => v), Error);
	}
});
