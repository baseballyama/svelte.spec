import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.abort.disconnect'],
	description: 'The abort signal of a derived aborts when the last reaction that depends on it stops depending on it (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['derived aborted']);
	}
});
