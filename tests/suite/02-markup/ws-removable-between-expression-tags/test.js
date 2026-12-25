import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.whitespace.removable', 'markup.whitespace.interior'],
	description: 'In the SVG namespace outside a text element, a text node between two expression tags is removed only if it is a single U+0020; other white space next to expression tags is kept unchanged',
	kind: 'runtime',

	test({ target, assert }) {
		assert.deepEqual(
			[...target.querySelectorAll('g')].map((g) => g.textContent),
			['ab', 'a  b', 'a\tb', 'a x b', 'ab']
		);
	},

	testServer({ html, assert }) {
		const text = html.replace(/<!--.*?-->/g, '');
		assert.ok(text.includes('<g>ab</g><g>a  b</g><g>a\tb</g><g>a x b</g>'));
	}
});
