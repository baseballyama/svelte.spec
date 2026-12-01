import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.derived.falsy'],
	description: 'derived throws an Error when stores is a sparse array, because a hole counts as the element undefined',
	kind: 'runtime',

	test({ module: m, assert }) {
		const a = m.writable(1);
		// eslint-disable-next-line no-sparse-arrays
		assert.throws(() => m.derived([, a], (v) => v), Error);
		assert.throws(() => m.derived([undefined, a], (v) => v), Error);
	}
});
