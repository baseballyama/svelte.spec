import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.whitespace.pre-newline'],
	description: 'A line feed that starts the content of pre once a comment before it is removed is not part of the content',
	kind: 'runtime',
	html: '<pre>x</pre>',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('pre').textContent, 'x');
	}
});
