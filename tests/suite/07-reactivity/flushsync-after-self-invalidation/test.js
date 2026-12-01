import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation', 'batch.flushsync.nested'],
	description: 'An effect that writes a source it read for the first time in the same run and then calls flushSync() runs again (expected failure: the reference throws an internal TypeError)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs.at(-1), 'run 1');
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
	}
});
