import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.output.head-empty', 'ssr.output.body'],
	description: 'Without svelte:head content, injected CSS or hydratable values, the head of the server output has no element and no text',
	kind: 'ssr',
	html: '<p>a</p><p>b</p>',
	head: '',
	testServer({ head, assert }) {
		assert.equal(head.replace(/<!--[\s\S]*?-->/g, '').trim(), '');
	}
});
