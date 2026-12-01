import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.whitespace.pre"],
	description: "White space inside pre and its descendants is preserved",
	kind: "runtime",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('pre').textContent, '  a    b  \n\n  ');
	}
});
