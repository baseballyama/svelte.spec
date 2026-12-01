import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation'],
	description: 'Self-invalidation does not depend on the order of the write and the read: an effect that writes a source before reading it runs a second time',
	kind: 'runtime',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['run 10', 'run 10']);
	}
});
