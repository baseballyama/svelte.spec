import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.effect'],
	description: 'An error thrown by an $effect in the content is handled',
	kind: 'runtime',
	html: '<p>failed: effect</p>',
	ssrHtml: '<p>child</p>',
	test({ logs, assert }) {
		assert.deepEqual(logs, ['pre', 'onerror effect']);
	}
});
