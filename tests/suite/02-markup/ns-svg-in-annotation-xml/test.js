import { defineTest } from '#harness';

const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
const all = (root) => [...root.querySelectorAll('*')].map(ns);

export default defineTest({
	spec: ['ns.nested-foreign', 'ns.children-mathml', 'ns.element'],
	description: 'An svg element directly in an annotation-xml element, also through a block, is an SVG element, as the HTML parser creates it',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test: ({ target, assert }) => {
		const expected = ['math:mathml', 'semantics:mathml', 'annotation-xml:mathml', 'svg:svg', 'g:svg'];
		assert.deepEqual(all(target), [...expected, ...expected]);
	}
});
