import { defineTest } from '#harness';

export default defineTest({
	spec: ["ns.svg-a-children","ns.root-inferred"],
	description: "A top-level a whose children are SVG elements is an SVG element (client only: hydration adopts the elements that the HTML parser creates from the server output)",
	kind: "runtime",
	modes: ["client"],
	test: ({ target, assert }) => {
		const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
		assert.deepEqual([...target.querySelectorAll('*')].map(ns), ["a:svg","rect:svg"]);
	}
});
