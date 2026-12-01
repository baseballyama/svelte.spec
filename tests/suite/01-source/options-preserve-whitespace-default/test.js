import { defineTest } from '#harness';

export default defineTest({
spec: ['options.preserve-whitespace'],
	description: 'By default, white space in the template is collapsed (near miss)',
	kind: 'runtime',

	test({ target, assert }) {
		assert.notEqual(target.querySelector('div').textContent, '   a\n\n   b   ');
	}
});
