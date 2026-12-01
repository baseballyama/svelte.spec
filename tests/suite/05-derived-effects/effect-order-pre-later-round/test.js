import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.order.pre-before-user', 'effect.pre.timing', 'effect.order.rounds'],
	description: 'A $effect.pre invalidated by a user effect runs in a later round of the same flush, after the user effects of the earlier round',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['user a 1', 'user2 a 1', 'pre b 1']);
	}
});
