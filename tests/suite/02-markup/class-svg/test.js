import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.class.svg"],
	description: "class on SVG elements is set as an attribute",
	kind: "runtime",
	html: "<svg class=\"a b\"><rect class=\"c\"></rect></svg>",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('rect').getAttribute('class'), 'c');
	}
});
