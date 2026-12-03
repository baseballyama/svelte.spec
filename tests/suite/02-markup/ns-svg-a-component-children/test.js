import { defineTest } from '#harness';

export default defineTest({
	spec: ['ns.svg-a-children', 'ns.root-inferred'],
	description: 'An a element in the children of a component, whose children are SVG elements, is an SVG element even though an HTML element encloses the component',
	kind: 'runtime',
	modes: ["client", "hydrate"],
	test: ({ target, assert }) => {
		const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
		assert.deepEqual([...target.querySelectorAll('*')].map(ns), ["div:html", "svg:svg", "a:svg", "text:svg"]);
	}
});
