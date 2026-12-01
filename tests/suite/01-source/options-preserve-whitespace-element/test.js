import { defineTest } from '#harness';

export default defineTest({
spec: ['options.preserve-whitespace'],
	description: '<svelte:options preserveWhitespace /> keeps white space as written',
	kind: 'runtime',

	test({ target, assert }) {
		assert.equal(target.querySelector('div').textContent, '   a\n\n   b   ');
	}
});
