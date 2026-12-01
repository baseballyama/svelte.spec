import { defineTest } from '#harness';

export default defineTest({
spec: ['source.trailing-whitespace'],
	description: 'A source text of white space only renders nothing',
	kind: 'runtime',
	html: '',

	test({ target, assert }) {
		assert.equal(target.textContent, '');
	}
});
