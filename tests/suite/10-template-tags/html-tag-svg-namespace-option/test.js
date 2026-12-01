import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.namespace"],
	description: "In a component whose namespace is svg, the markup of an HTML tag at the root is parsed in the SVG namespace (client only: the target is an HTML element, so server output reparsed there is in the HTML namespace)",
	kind: "runtime",
	modes: ["client"],
	html: "<circle r=\"1\"></circle><rect></rect>",

	test({ target, assert }) {
		assert.equal(target.querySelector('circle').namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
