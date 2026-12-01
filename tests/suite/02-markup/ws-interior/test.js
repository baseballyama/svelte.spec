import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.whitespace.interior"],
	description: "White space inside text and next to expression tags is kept",
	kind: "runtime",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('p').textContent, 'a   b x   y  c');
	}
});
