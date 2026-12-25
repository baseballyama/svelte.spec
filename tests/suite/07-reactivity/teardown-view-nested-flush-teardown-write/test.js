import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-own-writes', 'reactivity.effect.teardown-previous-values', 'reactivity.inv.teardown-view'],
	description: 'A teardown run by a flushSync() that a user effect calls reverts the write that a teardown made before the call, since the nested flush processes the batch of that write',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['0 0']);
	}
});
