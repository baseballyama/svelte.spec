import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.order.rounds', 'effect.order.siblings'],
	description: 'A user effect that a re-run of an $effect.pre creates and that invalidates itself in its first run runs again in a later round, after the other user effects',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['A0', 'B1', 'A1']);
	}
});
