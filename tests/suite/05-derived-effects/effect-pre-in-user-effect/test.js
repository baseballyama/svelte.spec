import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.pre.immediate', 'effect.order.pre-before-user'],
	description: 'A $effect.pre created inside a $effect runs before the $effect.pre call returns. When both depend on a changed value, the existing nested $effect.pre runs first, in the pre phase of the flush; then the parent re-runs, destroying it and creating a new one that runs immediately. Effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		assert.deepEqual(logs, ['user start 0', 'pre in user 0', 'user end 0']);
		logs.length = 0;
		flushSync(() => target.querySelector('button').click());
		assert.deepEqual(logs, ['pre in user 1', 'user start 1', 'pre in user 1', 'user end 1']);
	}
});
