import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.namespace"],
	description: "Inside a math element, an HTML tag with sibling nodes parses its markup in the MathML namespace",
	kind: "runtime",
	html: "<math><mi>x</mi><mo>+</mo></math>",

	test({ target, assert }) {
		assert.equal(target.querySelector('mi').namespaceURI, 'http://www.w3.org/1998/Math/MathML');
	}
});
