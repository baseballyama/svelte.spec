import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.whitespace.nbsp"],
	description: "No-break spaces are not white space",
	kind: "runtime",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('p').textContent, '\u00a0a\u00a0');
		assert.equal(target.querySelector('span').textContent, '\u00a0');
	}
});
