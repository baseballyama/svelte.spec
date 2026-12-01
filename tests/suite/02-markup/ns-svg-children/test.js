import { defineTest } from '#harness';

export default defineTest({
	spec: ["ns.svg-names","ns.children-svg","ns.element","ns.svg-root-element"],
	description: "An svg element and its children are in the SVG namespace",
	kind: "runtime",
	modes: ["client","hydrate"],
	test: ({ target, assert }) => {
		const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
		assert.deepEqual([...target.querySelectorAll('*')].map(ns), ["div:html","svg:svg","g:svg","rect:svg","foo:svg"]);
	}
});
