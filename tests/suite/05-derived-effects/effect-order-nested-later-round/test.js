import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.order.siblings', 'effect.order.rounds'],
	description: 'A user effect created by another user effect runs in a later round of the flush, after the later siblings of its parent',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		assert.deepEqual(logs, ['P 0', 'S 0', 'C 0']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['P 0', 'S 0', 'C 0', 'P 1', 'S 1', 'C 1']);
	}
});
