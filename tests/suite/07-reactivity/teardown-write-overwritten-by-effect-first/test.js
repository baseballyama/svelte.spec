import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-own-writes', 'reactivity.inv.teardown-view'],
	description: 'When a user effect writes a source that a teardown wrote earlier in the same commit, the later teardowns see the value from before both writes',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['0 0']);
	}
});
