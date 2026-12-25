import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.whitespace.svg-text'],
	description: 'In an SVG text element, white space between two expression tags is kept unchanged, and white space next to an element is kept as a single space',
	kind: 'runtime',

	test({ target, assert }) {
		assert.deepEqual(
			[...target.querySelectorAll('text')].map((g) => g.textContent),
			['a b', 'a  b', 'a b']
		);
	}
});
