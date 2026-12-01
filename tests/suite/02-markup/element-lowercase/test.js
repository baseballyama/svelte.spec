import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.element.lowercase","markup.element.server"],
	description: "HTML tag names are lowercased; SVG tag names keep their case",
	kind: "runtime",
	html: "<div>a</div><svg><clipPath id=\"c\"></clipPath></svg>",
	test: ({ target, assert }) => {
		assert.equal(target.firstElementChild.localName, 'div');
		assert.equal(target.querySelector('svg').firstElementChild.localName, 'clipPath');
	}
});
