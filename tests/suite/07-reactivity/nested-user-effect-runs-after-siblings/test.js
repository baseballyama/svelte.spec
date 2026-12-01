import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.nested-user-order'],
	description: 'A user effect created by a running user effect runs in the next batch of the same flush, after the remaining user effects of the current batch',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['A', 'B', 'A1']);
	}
});
