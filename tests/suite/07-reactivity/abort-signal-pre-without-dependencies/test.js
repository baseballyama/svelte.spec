import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.abort.destroy'],
	description: 'The abort signal of a pre effect that read no signal, returned no teardown and has no children is aborted when the effect is destroyed (expected failure: the reference drops such an effect from the tree and never aborts its signal)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['aborted']);
	}
});
