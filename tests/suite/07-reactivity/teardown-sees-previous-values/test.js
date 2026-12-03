import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-previous-values', 'reactivity.inv.teardown-view'],
	description: 'A teardown run by a flush sees sources and deriveds as they were before the writes of the batch being flushed',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['run 0 0', 'teardown 0 0', 'run 1 2']);
	}
});
