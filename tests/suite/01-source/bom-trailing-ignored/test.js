import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.trailing-whitespace', 'source.bom.not-elsewhere'],
	description: 'U+FEFF is ECMAScript white space, so it is ignored in the white space that ends the source text',
	kind: 'runtime',

	test({ target, assert }) {
		assert.equal(target.textContent, 'a');
	},

	testServer({ html, assert }) {
		assert.ok(!html.includes('\uFEFF'));
	}
});
