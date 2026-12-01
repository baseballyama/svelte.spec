import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.switch'],
	description: 'Assigning the same component again does not recreate the instance',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['create A']);
	}
});
