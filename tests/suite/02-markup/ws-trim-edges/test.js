import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.whitespace.trim-edges"],
	description: "White space at the edges of fragments is removed",
	kind: "runtime",
	html: "<p>a</p> b",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('p').textContent, 'a');
	}
});
