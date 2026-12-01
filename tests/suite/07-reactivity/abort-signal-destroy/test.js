import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.abort.destroy'],
	description: 'The abort signal of an effect aborts when the effect is destroyed, before its teardown runs',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['aborted', 'teardown']);
	}
});
