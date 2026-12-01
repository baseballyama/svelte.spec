import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.event', 'svelte-window.no-output'],
	description: 'An event attribute of svelte:window listens on window and renders nothing',
	kind: 'runtime',
	html: '<output></output>',
	test({ target, window, flushSync, assert }) {
		const [output] = target.querySelectorAll('output');
		window.dispatchEvent(new window.KeyboardEvent('keydown', { key: 'a' }));
		document.body.dispatchEvent(new window.KeyboardEvent('keydown', { key: 'b', bubbles: true }));
		flushSync();
		if (output.textContent !== 'a,b') throw new Error('got ' + output.textContent);
	}
});
