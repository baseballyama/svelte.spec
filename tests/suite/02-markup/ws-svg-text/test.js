import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.whitespace.svg-text"],
	description: "Inside an SVG text element white space between nodes is kept as a space",
	kind: "runtime",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('text').textContent, 'a b');
	}
});
