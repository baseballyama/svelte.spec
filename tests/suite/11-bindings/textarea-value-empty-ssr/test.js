import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.textarea'],
	description: 'When the bound value of a textarea is falsy, the server renders the children; the client shows the bound value',
	kind: 'runtime',
	ssrHtml: '<textarea>child</textarea>',

	test({ target, assert }) {
		const [textarea] = target.querySelectorAll('textarea');
		assert.equal(textarea.value, '');
	}
});
