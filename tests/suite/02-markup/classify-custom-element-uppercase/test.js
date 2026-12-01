import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.classify.custom-element"],
	description: "A capitalized name with `-` is a regular (custom) element",
	kind: "runtime",
	html: "<a-b x=\"1\"></a-b>",
	test: ({ target, assert }) => {
		assert.equal(target.firstElementChild.localName, 'a-b');
	}
});
