import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-previous-values', 'reactivity.inv.teardown-view'],
	description: "A write made by an effect that a nested flushSync() runs is visible to a teardown that the enclosing flush runs afterwards, next to the previous value of a source that the enclosing batch wrote",
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['0 1']);
	}
});
