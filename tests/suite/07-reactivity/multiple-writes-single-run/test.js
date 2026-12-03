import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.coalesce', 'reactivity.inv.batching'],
	description: 'Writes made before a flush belong to one batch: each dependent effect runs once, with the final values',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['effect 0 0', 'effect 2 2']);
	}
});
