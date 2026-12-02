import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.regular-elsewhere', 'svelte-head.client.insert', 'svelte-head.server'],
	description: 'A title in a snippet declared outside svelte:head is a regular element: rendering the snippet in svelte:head inserts a title element into the head',
	kind: 'runtime',
	html: '<p>x</p>',
	head: '<title>Cool</title>',
	test({ document, assert }) {
		assert.equal(document.head.querySelectorAll('title').length, 1);
		assert.equal(document.title, 'Cool');
	}
});
