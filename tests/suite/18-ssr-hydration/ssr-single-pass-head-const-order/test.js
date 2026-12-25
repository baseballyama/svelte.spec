import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.single-pass'],
	description: 'Server rendering evaluates the content of svelte:head before the rest of the template, a title element after the other nodes of its fragment, and a const tag before the other nodes of its fragment',
	kind: 'ssr',
	html: '<p>first</p> <u>text</u>const',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, ['meta', 'title', 'first', 'const', 'text']);
	}
});
