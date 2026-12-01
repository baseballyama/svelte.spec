import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.invalidated-during-user-effects', 'batch.flushsync.nested'],
	description: 'A write made by a user effect after it called flushSync() still defers the effects it invalidates to the next batch',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['first', 'third', 'second 1']);
	}
});
