import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.whitespace.collapse-between', 'markup.comment.removed'],
	description: 'When removing a comment makes two text nodes adjacent, the leading white space of the second is dropped after the trailing white space of the first',
	kind: 'runtime',
	html: '<p>a b</p>',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('p').textContent, 'a b');
	}
});
