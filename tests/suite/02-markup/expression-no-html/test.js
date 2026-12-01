import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.expression-tag.no-html"],
	description: "Markup in a String is rendered as text",
	kind: "runtime",
	html: "<p>&lt;b&gt;x&lt;/b&gt;</p>",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('p').children.length, 0);
	}
});
