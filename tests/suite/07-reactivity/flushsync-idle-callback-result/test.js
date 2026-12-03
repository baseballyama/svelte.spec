import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.idle', 'batch.flushsync.callback'],
	description: 'With nothing pending, flushSync() runs nothing and returns undefined, and flushSync(fn) calls fn and returns its result',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		assert.deepEqual(logs, ['idle undefined result value']);
	}
});
