import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation'],
	description: 'Near miss: a write to a source that the effect does not depend on after its run does not schedule the effect again',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['run 0']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['run 0', 'run 1']);
	}
});
