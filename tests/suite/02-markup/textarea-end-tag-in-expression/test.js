import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.textarea.content'],
	description: 'An end tag inside an expression tag does not end the content of a textarea',
	kind: 'runtime',
	test({ target, assert }) {
		assert.equal(target.querySelector('textarea').value, '</textarea>');
	}
});
