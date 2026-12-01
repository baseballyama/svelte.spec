import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.event.capture', 'svelte-window.event'],
	description: 'A capture event attribute of svelte:window runs before handlers of descendants; a bubble one after',
	kind: 'runtime',
	test({ target, logs, assert }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['window capture', 'button', 'window bubble']);
	}
});
