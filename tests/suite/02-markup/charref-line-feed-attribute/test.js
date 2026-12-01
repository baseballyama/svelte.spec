import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.charref.attribute-line-feed"],
	description: "A reference to U+000A stays a line feed in an attribute value",
	kind: "runtime",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('div').title, 'a\nb');
	}
});
