import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.invalidated-during-user-effects'],
	description: 'A user effect that was clean when the flush collected it and is invalidated by an earlier user effect of the same flush runs after the remaining user effects, in the next batch',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['E1 a=0', 'E2 b=0', 'E3 a=0']);
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['E1 a=1', 'E3 a=1', 'E2 b=10']);
	}
});
