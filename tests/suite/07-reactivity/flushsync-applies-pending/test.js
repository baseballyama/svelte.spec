import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.applies', 'batch.flushsync.idle', 'batch.inv.flush-completeness'],
	description: 'flushSync() synchronously flushes pending changes (DOM and effects) and returns undefined; with nothing pending it does nothing',
	kind: 'runtime',
	test({ target, assert, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		assert.deepEqual(logs, ['effect 1', 'flushed 1 undefined', 'again undefined']);
	}
});
