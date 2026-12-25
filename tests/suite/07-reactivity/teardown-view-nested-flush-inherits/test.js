import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-previous-values', 'reactivity.inv.teardown-view'],
	description: 'A teardown run by a flushSync() that a user effect calls also reverts the writes of the batch of the enclosing flush',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['0 0']);
	}
});
