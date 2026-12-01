import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.bind.scroll-initial'],
	description: 'bind:scrollX/scrollY overwrite the initial value with the window position and do not scroll to it',
	kind: 'runtime',
	html: '<output>0 0</output>',
	ssrHtml: '<output>60 50</output>',
	test({ logs, assert }) {
		assert.deepEqual(logs, []);
	}
});
