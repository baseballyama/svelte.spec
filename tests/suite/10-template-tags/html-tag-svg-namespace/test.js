import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.namespace"],
	description: "Inside an svg element, the markup of an HTML tag is parsed in the SVG namespace",
	kind: "runtime",
	html: "<svg><g><circle r=\"1\"></circle><rect width=\"2\"></rect></g></svg>",

	test({ target, assert }) {
		assert.equal(target.querySelector('circle').namespaceURI, 'http://www.w3.org/2000/svg');
		assert.equal(target.querySelector('rect').namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
