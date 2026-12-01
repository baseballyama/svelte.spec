import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.evaluated-by-dependents'],
	description: 'A derived that an effect depends on is re-evaluated during the flush, when the effect is checked, not when its dependency is written',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['evaluate 0', 'effect 0', 'written']);
		flushSync();
		assert.deepEqual(logs, ['evaluate 0', 'effect 0', 'written', 'evaluate 1', 'effect 1']);
	}
});
