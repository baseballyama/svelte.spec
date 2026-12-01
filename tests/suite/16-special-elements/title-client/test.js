import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.client'],
	description: 'A title element sets document.title and updates it',
	kind: 'runtime',
	head: '<title>Hello world!</title>',
	test({ target, document, flushSync, assert }) {
		assert.equal(document.title, 'Hello world!');
		target.querySelector('button').click();
		flushSync();
		assert.equal(document.title, 'Hello there!');
		assert.equal(document.head.querySelectorAll('title').length, 1);
	}
});
