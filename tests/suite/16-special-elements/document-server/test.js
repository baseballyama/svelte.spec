import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.server'],
	description: 'Server rendering outputs nothing for svelte:document and does not evaluate its attributes',
	kind: 'runtime',
	modes: ['server'],
	ssrHtml: '<p>unset</p>',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, []);
	}
});
