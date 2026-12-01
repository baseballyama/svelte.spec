import { defineTest } from '#harness';

export default defineTest({
spec: ['options.preserve-whitespace'],
	description: 'With preserveWhitespace, white space in the template is kept as written',
	kind: 'runtime',
	compileOptions: { preserveWhitespace: true },

	test({ target, assert }) {
		assert.equal(target.querySelector('div').textContent, '   a\n\n   b   ');
	},

	testServer({ html, assert }) {
		assert.ok(html.includes('<div>   a\n\n   b   </div>'));
	}
});
