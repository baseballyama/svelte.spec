import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.whitespace.collapse-between', 'markup.comment.removed'],
	description: 'Each text node is collapsed on its own: a run of white space that two comments split leaves two spaces, one comment leaves one',
	kind: 'runtime',
	html: '<p><b>e</b> tail</p><p><b>e</b> tail</p>',
	test: ({ target, assert }) => {
		const [one, two] = target.querySelectorAll('p');
		assert.equal(one.textContent, 'e tail');
		assert.equal(two.textContent, 'e  tail');
	}
});
