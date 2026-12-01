import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-own-writes'],
	description: 'A write made by a teardown is visible to it even when the written value equals the current one (the teardown otherwise sees the value from before the batch)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		flushSync(() => target.querySelector('button').click());
		assert.deepEqual(logs, ['before: 0 10', 'after: 1 20']);
	}
});
