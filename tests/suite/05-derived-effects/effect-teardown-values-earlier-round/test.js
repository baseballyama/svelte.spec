import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.teardown.values'],
	description: 'A value written by an effect in an earlier round of a flush, before another effect ran with it, is seen by the teardown of that effect when it is torn down in a later round of the same flush; it is not reverted to the value from before the flush (svelte sample effect-loop-teardown-value). Effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		flushSync(() => target.querySelector('button').click());
		assert.deepEqual(logs, ['setup: two', 'cleanup: two']);
	}
});
