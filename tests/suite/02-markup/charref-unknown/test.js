import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.charref.unknown"],
	description: "Unknown references and `&#` without digits are kept literally",
	kind: "runtime",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('p').textContent, "&foo;|&#;|&#x;|a & b|&");
	}
});
