import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.namespace"],
	description: "Inside an svg element, an HTML tag with sibling nodes parses its markup in the SVG namespace",
	kind: "runtime",
	html: "<svg><circle r=\"1\"></circle><rect></rect></svg>",

	test({ target, assert }) {
		assert.equal(target.querySelector('circle').namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
