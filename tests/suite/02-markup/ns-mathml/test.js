import { defineTest } from '#harness';

export default defineTest({
	spec: ["ns.mathml-names","ns.children-mathml"],
	description: "math and its children are in the MathML namespace",
	kind: "runtime",
	modes: ["client","hydrate"],
	test: ({ target, assert }) => {
		const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
		assert.deepEqual([...target.querySelectorAll('*')].map(ns), ["math:mathml","mrow:mathml","mi:mathml","mo:mathml","foo:mathml"]);
	}
});
