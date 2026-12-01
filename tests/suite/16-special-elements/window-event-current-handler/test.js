import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.event.current-handler'],
	description: 'The current value of the handler expression is called; a nullish value ignores the event',
	kind: 'runtime',
	test({ target, window, flushSync, logs, assert }) {
		const [second, none] = target.querySelectorAll('button');
		window.dispatchEvent(new window.Event('resize'));
		second.click();
		flushSync();
		window.dispatchEvent(new window.Event('resize'));
		none.click();
		flushSync();
		window.dispatchEvent(new window.Event('resize'));
		assert.deepEqual(logs, ['first resize', 'second resize']);
	}
});
