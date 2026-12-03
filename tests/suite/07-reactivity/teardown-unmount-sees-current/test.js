import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-current-values-outside-flush', 'reactivity.inv.teardown-view'],
	description: 'A teardown that runs outside a flush (here when an effect root is destroyed from an event handler) sees the current values, including writes not yet flushed',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['run 0', 'teardown 1']);
		flushSync();
		assert.deepEqual(logs, ['run 0', 'teardown 1']);
	}
});
