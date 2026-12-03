import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.microtask', 'batch.flushsync.applies'],
	description: 'A batch flushed by flushSync() before its microtask runs is not flushed again by the microtask: the effect runs once',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, assert, logs }) {
		target.querySelector('button').click();
		await Promise.resolve();
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(logs, ['effect 0', 'effect 1', 'flushed']);
	}
});
