import { defineTest } from '#harness';

export default defineTest({
	spec: ["ns.root-inferred"],
	description: "A fragment with a non-SVG element is in the HTML namespace",
	kind: "runtime",
	modes: ["client","hydrate"],
	test: ({ target, assert }) => {
		const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
		assert.deepEqual([...target.querySelectorAll('*')].map(ns), ["rect:html","div:html"]);
	}
});
