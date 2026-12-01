import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.callback'],
	description: 'flushSync(fn) flushes pending changes, calls fn, flushes the changes fn made, and returns the result of fn',
	kind: 'runtime',
	test({ target, assert, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		assert.deepEqual(logs, ['effect 1 0', 'fn 1 0', 'effect 1 1', 'returned result 1 1']);
	}
});
