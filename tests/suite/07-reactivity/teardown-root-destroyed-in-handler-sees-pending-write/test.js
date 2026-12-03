import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-current-values-outside-flush', 'reactivity.inv.teardown-view'],
	description: 'A teardown run outside a flush, because an event handler destroys an $effect.root right after a write, sees the written value although it has not been flushed',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['teardown saw 0 reads 5']);
	}
});
