import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.teardown-no-boundary'],
	description: 'An exception thrown by a teardown with no error boundary propagates out of the operation that destroyed the effect, and the remaining teardowns of that destruction do not run',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['td1', 'caught boom']);
	}
});
