import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.event', 'svelte-window.directives-allowed'],
	description: 'In legacy mode, an on: directive of svelte:window listens on window and updates the component',
	kind: 'runtime',
	html: '<output>true</output>',
	test({ target, window, flushSync, assert }) {
		const [output] = target.querySelectorAll('output');
		window.dispatchEvent(new window.Event('click'));
		flushSync();
		assert.equal(output.textContent, 'false');
		window.dispatchEvent(new window.Event('click'));
		flushSync();
		assert.equal(output.textContent, 'true');
	}
});
