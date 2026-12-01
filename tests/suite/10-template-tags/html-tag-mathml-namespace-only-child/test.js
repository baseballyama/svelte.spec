import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.namespace"],
	description: "Inside a MathML element, an HTML tag that is the only child parses its markup in the MathML namespace",
	kind: "runtime",
	html: "<math><mrow><mi>y</mi></mrow></math>",

	test({ target, assert }) {
		assert.equal(target.querySelector('mi').namespaceURI, 'http://www.w3.org/1998/Math/MathML');
	}
});
