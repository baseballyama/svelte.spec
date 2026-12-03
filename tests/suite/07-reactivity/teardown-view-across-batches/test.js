import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-view-batches', 'reactivity.inv.teardown-view'],
	description: 'Within one flush, a teardown run by a later batch sees the writes of earlier batches of the flush (only the writes of its own batch are reverted)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		flushSync(() => target.querySelector('button').click());
		assert.deepEqual(logs, ['setup: two', 'cleanup: two']);
	}
});
