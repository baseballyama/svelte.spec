import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.nullish'],
	description: 'Undefined and null contribute the empty string to the title text',
	kind: 'runtime',
	head: '<title>x1&amp;</title>',
	test({ document, assert }) {
		assert.equal(document.title, 'x1&');
	}
});
