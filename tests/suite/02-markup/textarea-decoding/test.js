import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.textarea.decoding","html.textarea.dynamic-content"],
	description: "Text in textarea content with expressions is decoded as in attribute values",
	kind: "runtime",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('textarea').value, '&ampx & 1');
	}
});
