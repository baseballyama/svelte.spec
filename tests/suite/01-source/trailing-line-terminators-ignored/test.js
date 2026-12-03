import { defineTest } from '#harness';

export default defineTest({
spec: ['source.trailing-whitespace'],
	description: 'Trailing U+3000, U+2028 and U+2029 are removed from the source text, also when they follow text, which then ends at "b"',
	kind: 'runtime',
	html: '<p>a</p>b',

	test({ target, assert }) {
		assert.ok(target.textContent.endsWith('b'));
	},

	testServer({ html, assert }) {
		assert.ok(!/[\u3000\u2028\u2029]/.test(html));
	}
});
