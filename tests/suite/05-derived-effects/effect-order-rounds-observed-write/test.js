import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.order.rounds.observed-write'],
	description: 'A user effect that depends on a value written by an earlier user effect of the same round, and runs after that write, observes the written value and is not run again for it in a later round (svelte sample effect-write-during-commit-no-rerun). Effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		logs.length = 0;
		flushSync(() => target.querySelector('button').click());
		assert.deepEqual(logs, ['x 2']);
	}
});
