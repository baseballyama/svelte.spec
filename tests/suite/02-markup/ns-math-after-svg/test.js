import { defineTest } from '#harness';

export default defineTest({
	spec: ["ns.svg-root-element"],
	description: 'A top-level math element is in the MathML namespace even after an svg element (expected to fail on the reference, which infers an SVG root fragment and creates math in the SVG namespace)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test: ({ target, assert }) => {
		const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
		assert.deepEqual([...target.querySelectorAll('*')].map(ns), ["svg:svg", "math:mathml", "mi:mathml"]);
	}
});
