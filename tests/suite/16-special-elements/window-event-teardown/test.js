import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.event.teardown'],
	description: 'The listeners of svelte:window are removed when the component is destroyed',
	kind: 'runtime',
	test({ target, window, flushSync, logs, assert }) {
		window.dispatchEvent(new window.Event('resize'));
		target.querySelector('button').click();
		flushSync();
		window.dispatchEvent(new window.Event('resize'));
		assert.deepEqual(logs, ['resize']);
	}
});
