import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.nested'],
	description: 'flushSync() may be called while an effect runs; it flushes the changes made so far before returning',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['other 0', 'other 1', 'after nested flush 1']);
	}
});
